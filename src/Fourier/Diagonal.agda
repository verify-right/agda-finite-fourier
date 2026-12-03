{-# OPTIONS --safe --without-K #-}
-- Polynomials of an operator that is diagonal in a basis.
-- If a linear map `to` sends Q to multiplication by μ ν at frequency ν,
-- then it sends p(Q) to multiplication by p(μ ν). Selector polynomials
-- interpolate an indicator on the eigenvalues; p(Q) is then the
-- projection onto one eigenvalue.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Diagonal (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Fourier.Duality R using (Signal; Linear; module Linear)
open import Polynomial.Vector semiring using (eval)
import Polynomial.Newton R as Newton

Op : ℕ → Set
Op n = Signal n → Signal n

-- p(Q) x for p = c + X·q, computed as c·x + q(Q)(Q x).
apply : ∀ {m n} → Vec Carrier m → Op n → Op n
apply [] Q x i = 0#
apply (c ∷ cs) Q x i = c * x i + apply cs Q (Q x) i

-- `to` sends Q to multiplication by μ.
Diagonal : ∀ {n} → Op n → Op n → Signal n → Set
Diagonal to Q μ = ∀ x ν → to (Q x) ν ≈ μ ν * to x ν

module _ {n} {to : Op n} (linear : Linear to) where
  open Linear linear

  zero-signal : ∀ x ν → to (λ _ → 0#) ν ≈ 0#
  zero-signal x ν = trans (respects _ (λ j → 0# * x j) (λ j → sym (zeroˡ (x j))) ν)
    (trans (scales 0# x ν) (zeroˡ _))

  diagonal-eval : ∀ {m Q μ} → Diagonal to Q μ → ∀ (p : Vec Carrier m) x ν →
    to (apply p Q x) ν ≈ eval p (μ ν) * to x ν
  diagonal-eval diag [] x ν = trans (zero-signal x ν) (sym (zeroˡ _))
  diagonal-eval {Q = Q} {μ} diag (c ∷ cs) x ν =
    trans (adds (λ i → c * x i) (apply cs Q (Q x)) ν)
    (trans (+-cong (scales c x ν)
      (trans (diagonal-eval diag cs (Q x) ν)
        (trans (*-cong refl (diag x ν)) (sym (*-assoc _ _ _)))))
    (trans (+-cong refl (*-cong (*-comm (eval cs (μ ν)) (μ ν)) refl))
      (sym (distribʳ (to x ν) c (μ ν * eval cs (μ ν))))))

  -- Selectors. The eigenvalue at ν is node (c ν); differences of nodes are units.
  module Select {k} (nodes : Vec Carrier k) (units : Newton.Units nodes)
    {Q : Op n} (c : Fin n → Fin k) (diag : Diagonal to Q (λ ν → lookup nodes (c ν))) where

    -- The polynomial taking the values y at the nodes.
    selector : (Fin k → Carrier) → Vec Carrier k
    selector = Newton.interpolate nodes units

    -- p(Q) multiplies frequency ν by y (c ν).
    select : ∀ y x ν → to (apply (selector y) Q x) ν ≈ y (c ν) * to x ν
    select y x ν = trans (diagonal-eval diag (selector y) x ν)
      (*-cong (Newton.at-nodes nodes units y (c ν)) refl)
