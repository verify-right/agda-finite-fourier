{-# OPTIONS --safe --without-K #-}
-- Constructive evaluation soundness for a quotient by a polynomial.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.PolynomialQuotientEval (R : CommutativeRing 0ℓ 0ℓ) where
open CommutativeRing R
import NTT.DensePolynomialLaws R as P

eval-modulus-multiple : ∀ {m n} (modulus : P.Poly m) (q : P.Poly n) (x : Carrier) →
  P.eval modulus x ≈ 0# → P.eval (P.mulP modulus q) x ≈ 0#
eval-modulus-multiple modulus q x root = trans (P.mul-eval modulus q x)
  (trans (*-cong root refl) (zeroˡ (P.eval q x)))

eval-quotient-sound : ∀ {m n k} (p : P.Poly m) (modulus : P.Poly n) (q : P.Poly k) (x : Carrier) →
  P.eval modulus x ≈ 0# → P.eval (P.plusP p (P.mulP modulus q)) x ≈ P.eval p x
eval-quotient-sound p modulus q x root = trans (P.plus-eval p (P.mulP modulus q) x)
  (trans (+-cong refl (eval-modulus-multiple modulus q x root)) (+-identityʳ (P.eval p x)))
