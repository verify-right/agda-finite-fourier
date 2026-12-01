{-# OPTIONS --safe --without-K #-}
open import Data.Nat.Base using (ℕ)
module NTT.Radix2SweepProduct (m : ℕ) (entry : ℕ → ℕ) where

open import Modular.Base using (normalize)
import Modular.Ring m as R
import NTT.Radix2Modular m entry as Exact
module A = Exact.A
import NTT.Radix2Sweep R.commutativeRing (normalize m) 1 entry as S
open import NTT.Radix2Index
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base as M using (Maybe; nothing; just)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
import Data.Vec.Base as V

-- The external input/output length is tracked by Vec. Internally the sweep
-- can report a malformed list; its correctness theorem rules this out.
finish : ∀ {n} → ℕ → List (V.Vec ℕ n) → Maybe (V.Vec ℕ n)
finish f (a ∷ []) = just (Exact.P.scale f a)
finish f _ = nothing

opaque
  sweepProduct : ∀ h → ℕ → A.Poly h → A.Poly h → Maybe (A.Poly h)
  sweepProduct h f a b = S.reverseRows 0 h
    (List.zipWith A.multiplyNTT (S.forwardRows 0 h (a ∷ [])) (S.forwardRows 0 h (b ∷ [])))
    M.>>= finish f

zip-rows : ∀ {X Y Z W : Set} (g : Y → Z → W) (a : X → Y) (b : X → Z) (t : X → W) →
  (∀ u → g (a u) (b u) ≡ t u) → (xs : List X) →
  List.zipWith g (List.map a xs) (List.map b xs) ≡ List.map t xs
zip-rows g a b t eq [] = refl
zip-rows g a b t eq (x ∷ xs) = cong₂ _∷_ (eq x) (zip-rows g a b t eq xs)

products-agree : ∀ h (a b : A.Poly h) →
  List.zipWith A.multiplyNTT (S.forwardRows 0 h (a ∷ [])) (S.forwardRows 0 h (b ∷ [])) ≡
  S.rows {h = 0} (A.unpackDense h (A.multiplyNTT (A.ntt h a) (A.ntt h b)))
products-agree h a b = trans (cong₂ (List.zipWith A.multiplyNTT)
    (S.forward-agrees h (A.input h a)) (S.forward-agrees h (A.input h b)))
  (zip-rows A.multiplyNTT (A.spectrum h a) (A.spectrum h b)
    (A.unpackDense h (A.multiplyNTT (A.ntt h a) (A.ntt h b)))
    (λ u → sym (A.unpack-times h a b u)) (S.paths (end 0 h)))

opaque
  unfolding sweepProduct A.invNTT
  sweep-agrees : ∀ h f (a b : A.Poly h) → sweepProduct h f a b ≡ just (A.product h f a b)
  sweep-agrees h f a b = cong (M._>>= finish f) (trans
    (cong (S.reverseRows 0 h) (products-agree h a b))
    (S.reverse-agrees {k = 0} h (A.unpackDense h (A.multiplyNTT (A.ntt h a) (A.ntt h b)))))

