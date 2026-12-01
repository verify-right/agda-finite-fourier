{-# OPTIONS --safe --without-K #-}
-- The algebraic homomorphism behind a single CRT split X² - z².
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticEvaluation (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R) where
open CommutativeRing R
open import Data.Product using (_,_)
open import NTT.QuadraticPair using (Pair; pair)
import NTT.QuadraticRing R _≈?_ w as Q
import Algebra.Solver.Ring.NaturalCoefficients.Default as Solver
import Algebra.Properties.Ring as RingProps
module S = Solver commutativeSemiring
module RP = RingProps ring
open S using (solve; _:=_; _:+_; _:*_)

eval : Carrier → Pair Carrier → Carrier
eval z (pair a b) = a + z * b

eval-cong : ∀ z {a b} → Q._≈Q_ a b → eval z a ≈ eval z b
eval-cong z (a , b) = +-cong a (*-cong refl b)

eval-multiply : ∀ z → z * z ≈ w → ∀ (a b : Pair Carrier) →
  eval z (Q._*Q_ a b) ≈ eval z a * eval z b
eval-multiply z root (pair a b) (pair c d) =
  trans (+-cong (+-cong refl (*-cong (sym root) refl)) refl)
    (solve 5 (λ z a b c d →
      ((a :* c :+ (z :* z) :* (b :* d)) :+ z :* (a :* d :+ b :* c)) :=
      ((a :+ z :* b) :* (c :+ z :* d))) refl z a b c d)

negative-square : ∀ z → (- z) * (- z) ≈ z * z
negative-square z = trans (sym (RP.-‿distribˡ-* z (- z)))
  (trans (-‿cong (sym (RP.-‿distribʳ-* z z))) (RP.-‿involutive (z * z)))

eval-negative-multiply : ∀ z → z * z ≈ w → ∀ a b →
  eval (- z) (Q._*Q_ a b) ≈ eval (- z) a * eval (- z) b
eval-negative-multiply z root = eval-multiply (- z) (trans (negative-square z) root)
