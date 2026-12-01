{-# OPTIONS --safe --without-K #-}
-- Evaluation invariant for a complete vector butterfly over any ring.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.VectorButterflyEvaluation (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Agda.Builtin.Nat using (Nat)
import Data.Fin.Base as Fin
import Data.Vec.Base as V
import Algebra.Properties.CommutativeSemigroup as CS
import Algebra.Properties.Ring as RP
import Order.Period *-monoid as Pow
import Polynomial.Negacyclic R nf nf-correct as VP
module Add = CS +-commutativeSemigroup
module Mul = CS *-commutativeSemigroup
module Ring = RP ring

plus : ∀ {n} → Carrier → V.Vec Carrier n → V.Vec Carrier n → V.Vec Carrier n
plus z = V.zipWith (λ a b → nf (a + z * b))
minus : ∀ {n} → Carrier → V.Vec Carrier n → V.Vec Carrier n → V.Vec Carrier n
minus z = V.zipWith (λ a b → nf (a + (- (z * b))))

linear-step : ∀ a b u v x z →
  (a + z * b) + x * (u + z * v) ≈ (a + x * u) + z * (b + x * v)
linear-step a b u v x z =
  trans (+-cong refl (distribˡ x u (z * v)))
  (trans (Add.interchange a (z * b) (x * u) (x * (z * v)))
    (+-cong refl (trans (+-cong refl (Mul.x∙yz≈y∙xz x z v))
      (sym (distribˡ z b (x * v))))))

eval-plus : ∀ {n} z (as bs : V.Vec Carrier n) x →
  VP.eval (plus z as bs) x ≈ VP.eval as x + z * VP.eval bs x
eval-plus z V.[] V.[] x = sym (trans (+-identityˡ (z * 0#)) (zeroʳ z))
eval-plus z (a V.∷ as) (b V.∷ bs) x =
  trans (+-cong (nf-correct (a + z * b)) (*-cong refl (eval-plus z as bs x)))
    (linear-step a b (VP.eval as x) (VP.eval bs x) x z)

minus-is-plus : ∀ {n} z (as bs : V.Vec Carrier n) (i : Fin.Fin n) →
  V.lookup (minus z as bs) i ≈ V.lookup (plus (- z) as bs) i
minus-is-plus z (a V.∷ as) (b V.∷ bs) Fin.zero =
  trans (nf-correct (a + (- (z * b))))
    (trans (+-cong refl (Ring.-‿distribˡ-* z b)) (sym (nf-correct (a + (- z) * b))))
minus-is-plus z (a V.∷ as) (b V.∷ bs) (Fin.suc i) = minus-is-plus z as bs i

eval-minus : ∀ {n} z (as bs : V.Vec Carrier n) x →
  VP.eval (minus z as bs) x ≈ VP.eval as x + (- z) * VP.eval bs x
eval-minus z as bs x = trans (VP.eval-cong (minus z as bs) (plus (- z) as bs) (minus-is-plus z as bs) x)
  (eval-plus (- z) as bs x)

-- Each half represents the same polynomial when evaluated at a root of the
-- corresponding factor X^n - z or X^n + z.
positive-root : ∀ {n} z (as bs : V.Vec Carrier n) x → Pow._^_ x n ≈ z →
  VP.eval (plus z as bs) x ≈ VP.eval (as V.++ bs) x
positive-root z as bs x root = trans (eval-plus z as bs x)
  (sym (trans (VP.eval-append as bs x) (+-cong refl (*-cong root refl))))

negative-root : ∀ {n} z (as bs : V.Vec Carrier n) x → Pow._^_ x n ≈ (- z) →
  VP.eval (minus z as bs) x ≈ VP.eval (as V.++ bs) x
negative-root z as bs x root = trans (eval-minus z as bs x)
  (sym (trans (VP.eval-append as bs x) (+-cong refl (*-cong root refl))))
