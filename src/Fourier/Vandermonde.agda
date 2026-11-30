{-# OPTIONS --safe --without-K #-}
-- Recovery of amplitudes at known nodes from power-sum checks.
-- Ported from Quest 30, Spectral/Vandermonde.agda; interpolation is
-- Newton's method from agda-polynomial-algebra.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Vandermonde (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Fin.Base as F using (Fin)
open import Algebra.FiniteSums R
open import Algebra.FinitePowerOrder *-monoid using (_^_)
import Polynomial.Newton R as N
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as Mul

-- The h-th power sum of the amplitudes x at the nodes.
check : ∀ {w} → Vec Carrier w → (Fin w → Carrier) → ℕ → Carrier
check {w} nodes x h = sum w (λ i → lookup nodes i ^ h * x i)

dot : ∀ {n} → Vec Carrier n → (Fin n → Carrier) → Carrier
dot [] f = 0#
dot (a ∷ as) f = a * f F.zero + dot as (λ i → f (F.suc i))

dot-cong : ∀ {n} (p : Vec Carrier n) {f g} → (∀ i → f i ≈ g i) → dot p f ≈ dot p g
dot-cong [] eq = refl
dot-cong (a ∷ p) eq = +-cong (*-cong refl (eq F.zero)) (dot-cong p (λ i → eq (F.suc i)))

-- Transposing evaluation turns power sums beginning at zero into values
-- of the polynomial at the nodes. Zero may be a node.
pair-checks : ∀ {n w} (p : Vec Carrier n) (nodes : Vec Carrier w) x →
  dot p (λ j → check nodes x (F.toℕ j)) ≈ sum w (λ i → N.eval p (lookup nodes i) * x i)
pair-checks {w = w} [] nodes x = sym (trans (sum-cong w _ _ (λ i → zeroˡ (x i))) (sum-zero w))
pair-checks {w = w} (a ∷ p) nodes x =
  trans (+-cong (*-cong refl (sum-cong w _ _ (λ i → *-identityˡ (x i))))
    (trans (dot-cong p (λ j → sum-cong w _ _ (λ i → Mul.xy∙z≈y∙xz (lookup nodes i) (lookup nodes i ^ F.toℕ j) (x i))))
           (pair-checks p nodes (λ i → lookup nodes i * x i))))
    (trans (+-cong (sym (sum-mulˡ w a x)) refl)
    (trans (sym (sum-add w _ _)) (sum-cong w _ _ (λ i → trans (+-cong refl
      (Mul.x∙yz≈yx∙z (N.eval p (lookup nodes i)) (lookup nodes i) (x i))) (sym (distribʳ (x i) a _))))))

-- Pair the checks with the coefficients of the i-th cardinal polynomial.
recover : ∀ {n} (nodes : Vec Carrier n) → N.Units nodes → (Fin n → Carrier) → Fin n → Carrier
recover nodes gaps h i = dot (N.interpolate nodes gaps (delta i)) h

recover-correct : ∀ {n} (nodes : Vec Carrier n) (gaps : N.Units nodes) x h →
  (∀ j → h j ≈ check nodes x (F.toℕ j)) → ∀ i → recover nodes gaps h i ≈ x i
recover-correct {n} nodes gaps x h eq i =
  trans (dot-cong p eq) (trans (pair-checks p nodes x)
   (trans (sum-cong n _ _ (λ j → *-cong (N.at-nodes nodes gaps (delta i) j) refl)) (select n i x)))
  where p = N.interpolate nodes gaps (delta i)
