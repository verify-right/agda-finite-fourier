{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import NTT.Radix2Index
module Fourier.ScheduleInverse (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (law : ∀ x → CommutativeRing._≈_ R (nf x) x)
  (tw rev : ∀ {k} → Path k → CommutativeRing.Carrier R) where

open CommutativeRing R
import NTT.Radix2Product R nf law tw rev as A
import NTT.Radix2Inverse R nf law 1 tw rev as Inv
import NTT.Radix2Layers R nf 1 tw rev as L
import Data.Vec.Base as V
import Data.Fin.Base as F
import Data.Nat.Base as N
import Relation.Binary.PropositionalEquality as E

Rel : ∀ {n} → V.Vec Carrier n → V.Vec Carrier n → Set
Rel a b = ∀ i → V.lookup a i ≈ V.lookup b i

take-rel : ∀ m {n} (a b : V.Vec Carrier (m N.+ n)) → Rel a b → Rel (V.take m a) (V.take m b)
take-rel (N.suc m) (x V.∷ a) (y V.∷ b) eq F.zero = eq F.zero
take-rel (N.suc m) (x V.∷ a) (y V.∷ b) eq (F.suc i) = take-rel m a b (λ j → eq (F.suc j)) i

drop-rel : ∀ m {n} (a b : V.Vec Carrier (m N.+ n)) → Rel a b → Rel (V.drop m a) (V.drop m b)
drop-rel N.zero a b eq = eq
drop-rel (N.suc m) (x V.∷ a) (y V.∷ b) eq = drop-rel m a b (λ j → eq (F.suc j))

unpack-rel : ∀ {k} h (a b : L.State k h) → (∀ p → Rel (a p) (b p)) →
  ∀ p → Rel (L.unpack h a p) (L.unpack h b p)
unpack-rel N.zero a b eq = eq
unpack-rel (N.suc h) a b eq = unpack-rel h (L.cut h a) (L.cut h b) cut
  where
  cut : ∀ p → Rel (L.cut h a p) (L.cut h b p)
  cut (lo p) = take-rel (width 1 h) (a p) (b p) (eq p)
  cut (hi p) = drop-rel (width 1 h) (a p) (b p) (eq p)

opaque
  unfolding A.ntt A.invNTT
  recover-preimage : ∀ h f → Inv.InverseSchedule 0 h → f * Inv.scale h ≈ 1# →
    (v a : A.Poly h) → Rel v (A.ntt h a) → Rel (A.invNTT h f v) a
  recover-preimage h f cert unit v a eq = Inv.scaled-recover h f cert unit
    (A.input h a) (A.unpackDense h v) match top
    where
    nearby : ∀ p → Rel (L.unpack h (A.input h v) p) (L.unpack h (A.input h (A.ntt h a)) p)
    nearby = unpack-rel h (A.input h v) (A.input h (A.ntt h a)) (λ { top → eq })
    match : ∀ p → Rel (A.unpackDense h v p) (A.spectrum h a p)
    match p = E.subst (Rel (A.unpackDense h v p))
      (L.unpack-of-blocks h (A.spectrum h a) (A.input h (A.ntt h a)) (λ { top → E.refl }) p) (nearby p)

-- The round trip, at the same generality as Radix2Product.inverse-forward.
inverse-forward : ∀ h f → Inv.InverseSchedule 0 h → f * Inv.scale h ≈ 1# →
  (a : A.Poly h) → Rel (A.invNTT h f (A.ntt h a)) a
inverse-forward h f cert unit a = recover-preimage h f cert unit (A.ntt h a) a (λ _ → refl)

import NTT.Radix2Address as Address
import NTT.Radix2Evaluation R nf law 1 tw rev as Eval
import Polynomial.Negacyclic R nf law as Poly
import Polynomial.Negacyclic R nf law as Product
open import NTT.VectorBlocks using (lookup-zip)

-- Show multiplicativity at a flat index, then apply the same preimage theorem.
product-correct : ∀ h f → Eval.RootSchedule 0 h → Inv.InverseSchedule 0 h →
  f * Inv.scale h ≈ 1# → (a b : A.Poly h) → Rel (A.product h f a b) (Poly.mul a b)
product-correct h f roots cert unit a b =
  recover-preimage h f cert unit (A.multiplyNTT (A.ntt h a) (A.ntt h b)) (Poly.mul a b) same
  where
  same : Rel (A.multiplyNTT (A.ntt h a) (A.ntt h b)) (A.ntt h (Poly.mul a b))
  same i rewrite lookup-zip A.times (A.ntt h a) (A.ntt h b) i =
    trans (law _) (trans (*-cong (A.dense-evaluation h roots a i) (A.dense-evaluation h roots b i))
      (trans (sym (Product.negacyclic-mul-eval a b (L.factorValue p) (A.leaf-root h roots p)))
        (sym (A.dense-evaluation h roots (Poly.mul a b) i))))
    where p = Address.pathAt h top i
