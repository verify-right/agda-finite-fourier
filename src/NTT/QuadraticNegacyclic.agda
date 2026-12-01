{-# OPTIONS --safe --without-K #-}
-- Quotient evaluation at u with u² = w, when w^n = -1.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticNegacyclic (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R) where
open CommutativeRing R
open import Agda.Builtin.Nat using (Nat) renaming (_*_ to _*ℕ_)
open import Data.Product using (_,_)
open import NTT.QuadraticPair using (pair)
import NTT.QuadraticRing R _≈?_ w as Q
module QR = CommutativeRing Q.commutativeRingQ
import Order.Period *-monoid as BasePow
import Order.Period QR.*-monoid as PairPow
import NTT.QuadraticPower R _≈?_ w as QPower
import NTT.DensePolynomialLaws Q.commutativeRingQ as Poly
import NTT.NegacyclicEvaluation Q.commutativeRingQ as Neg
import Algebra.Properties.Group +-group as Group

quadratic-even-root : (n : Nat) → BasePow._^_ w n ≈ (- 1#) →
  Q._≈Q_ (PairPow._^_ (pair 0# 1#) (n *ℕ 2)) (Q.neg Q.oneQ)
quadratic-even-root n root = Q.transQ (QPower.u-even-root n root) (refl , sym Group.ε⁻¹≈ε)

quadratic-quotient-sound : ∀ {m k} (n : Nat) (p : Poly.Poly m) (q : Poly.Poly k) →
  BasePow._^_ w n ≈ (- 1#) →
  Q._≈Q_ (Poly.eval (Poly.plusP p (Poly.mulP (Neg.modulus (n *ℕ 2)) q)) (pair 0# 1#))
           (Poly.eval p (pair 0# 1#))
quadratic-quotient-sound n p q root =
  Neg.negacyclic-eval-sound (n *ℕ 2) p q (pair 0# 1#) (quadratic-even-root n root)
