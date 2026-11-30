{-# OPTIONS --safe --without-K #-}
-- Vandermonde recovery computed in the integers modulo 17.
module Fourier.VandermondeExamples where

open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate)
open import Data.Fin.Base as F using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.ModuloRing 15 as F₁₇
import Fourier.Vandermonde F₁₇.commutativeRing as V
import Polynomial.Newton F₁₇.commutativeRing as N

-- Three amplitudes at the nodes 0, 3 and 5. Zero is allowed as a node.
nodes : Vec ℕ 3
nodes = 0 ∷ 3 ∷ 5 ∷ []

amplitudes : Fin 3 → ℕ
amplitudes = lookup (1 ∷ 4 ∷ 7 ∷ [])

-- Inverses modulo 17 of the differences 3 - 0, 5 - 0 and 5 - 3.
units : N.Units nodes
units = (λ { zero → 6 , refl ; (suc zero) → 7 , refl })
      , (λ { zero → 9 , refl })
      , (λ ())
      , tt

-- The power sums Σᵢ nodeᵢʰ · amplitudeᵢ for h = 0, 1, 2.
checks : Fin 3 → ℕ
checks h = V.check nodes amplitudes (F.toℕ h)

check-values : tabulate (λ h → F₁₇.normalize (checks h)) ≡ 12 ∷ 13 ∷ 7 ∷ []
check-values = refl

-- Three checks determine all three amplitudes.
recovered : tabulate (λ i → F₁₇.normalize (V.recover nodes units checks i)) ≡ 1 ∷ 4 ∷ 7 ∷ []
recovered = refl
