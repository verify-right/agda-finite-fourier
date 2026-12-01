{-# OPTIONS --safe --without-K #-}
-- Evaluation at an n-th root of -1 descends along X^n + 1.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.NegacyclicEvaluation (R : CommutativeRing 0ℓ 0ℓ) where
open CommutativeRing R
open import Agda.Builtin.Nat using (Nat; zero; suc)
import NTT.DensePolynomialLaws R as P
import Order.Period *-monoid as Pow
import NTT.PolynomialQuotientEval R as Quot

monomial : (n : Nat) → P.Poly n
monomial zero = P.con 1#
monomial (suc n) = 0# P.▹ monomial n

monomial-eval : ∀ n x → P.eval (monomial n) x ≈ Pow._^_ x n
monomial-eval zero x = refl
monomial-eval (suc n) x = trans (+-identityˡ (x * P.eval (monomial n) x))
  (*-cong refl (monomial-eval n x))

modulus : (n : Nat) → P.Poly n
modulus n = P.addP (P.constant n 1#) (monomial n)

modulus-root : ∀ n x → Pow._^_ x n ≈ (- 1#) → P.eval (modulus n) x ≈ 0#
modulus-root n x root = trans (P.add-eval (P.constant n 1#) (monomial n) x)
  (trans (+-cong (P.constant-eval n 1# x) (trans (monomial-eval n x) root)) (-‿inverseʳ 1#))

negacyclic-eval-sound : ∀ {m k} n (p : P.Poly m) (q : P.Poly k) (x : Carrier) →
  Pow._^_ x n ≈ (- 1#) →
  P.eval (P.plusP p (P.mulP (modulus n) q)) x ≈ P.eval p x
negacyclic-eval-sound n p q x root = Quot.eval-quotient-sound p (modulus n) q x (modulus-root n x root)
