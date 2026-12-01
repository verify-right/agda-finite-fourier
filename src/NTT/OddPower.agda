{-# OPTIONS --safe --without-K #-}
-- An involution raised to any positive odd exponent is itself.
open import Algebra.Bundles using (Monoid)
module NTT.OddPower {a ℓ} (M : Monoid a ℓ) where
open Monoid M
open import Data.Nat.Base using (ℕ; _+_; _*_)
import Data.Nat.Properties as Nat
import Relation.Binary.PropositionalEquality as E
import Algebra.Properties.Monoid.Mult M as Mult
import Order.Period M as Pow

odd-power : (u : Carrier) → u ∙ u ≈ ε → ∀ n → Pow._^_ u (2 * n + 1) ≈ u
odd-power u square n =
  trans (Mult.×-congˡ (E.cong (λ v → v + 1) (Nat.*-comm 2 n)))
  (trans (Mult.×-homo-+ u (n * 2) 1)
  (trans (∙-cong (Pow.period-multiple u 2 period n) (identityʳ u)) (identityˡ u)))
  where
  period : Pow.Period u 2
  period = trans (∙-cong refl (identityʳ u)) square
