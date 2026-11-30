{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/Local.agda.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Repair.Local (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
import Relation.Binary.PropositionalEquality as E
open import Fourier.Hermite R
open import Fourier.Repair.Checks R
open import Fourier.Vandermonde R using (check)
import Polynomial.Newton R as N
open import Algebra.FinitePowerOrder *-monoid using (_^_)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as A
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M

cancel-last : ∀ a b → (a - b) + b ≈ a
cancel-last a b = trans (+-assoc a (- b) b) (trans (+-cong refl (-‿inverseˡ b)) (+-identityʳ a))

module At {w s} (nodes : Vec Carrier w) where
  record Exceptions : Set where
    field
      count : ℕ
      rows : Selection count w
      fits : count ≤ s
      units : N.Units (selected rows nodes)

  module With (order : ℕ) (u : Carrier) (p : Fin w → Carrier) (z : Carrier) (bad : Exceptions) where
    open Exceptions bad
    private module T = Table nodes rows fits units

    first : (Fin s → Carrier) → (Fin s → Carrier) → Vec Carrier s
    first hp hx = T.coefficients (λ k → quotient order u z (p (embed rows k)) * T.amplitudes z hp hx k)

    correct : Off rows (λ i → p i ≈ z) → u * nat order ≈ 1# → z ^ order ≈ 1# → ∀ x hp hx →
      (∀ h → hp h ≈ check nodes (λ i → p i * x i) (F.toℕ h)) →
      (∀ h → hx h ≈ check nodes x (F.toℕ h)) →
      ∀ i → let y = p i
                v = lift nodes (first hp hx) i
            in (filter order u y * x i - y * v) + z * v ≈ z * x i
    correct agrees un root x hp hx ph xh i = trans (A.xy∙z≈xz∙y _ _ _)
      (trans (+-cong balance refl) switch)
      where
      y = p i
      v = lift nodes (first hp hx) i
      e = y - z
      d = quotient order u z y
      val : filter order u y * x i ≈ z * x i + e * (d * (e * x i))
      val = trans (*-cong (factor order u z un root y) refl)
        (trans (distribʳ (x i) z _) (+-cong refl (trans (*-assoc e _ _) (*-cong refl (*-assoc d e (x i))))))

      balance : filter order u y * x i + z * v ≈ z * x i + y * v
      balance with classify rows (λ j → p j ≈ z) agrees i
      ... | inj₂ yz = trans (+-cong (trans val (trans (+-cong refl (trans (*-cong (trans (+-cong yz refl) (-‿inverseʳ z)) refl) (zeroˡ _))) (+-identityʳ _)))
        (*-cong (sym yz) refl)) refl
      ... | inj₁ (k , eq) = trans (+-cong (trans val (+-cong refl (*-cong refl (sym hit)))) refl)
        (trans (+-assoc _ _ _) (+-cong refl (trans (sym (distribʳ v e z)) (*-cong (cancel-last y z) refl))))
        where
        desired = λ j → quotient order u z (p j) * ((p j - z) * x j)
        hit : v ≈ desired i
        hit = E.subst (λ j → lift nodes (first hp hx) j ≈ desired j) eq
          (trans (T.lift-at _ k) (*-cong refl (T.amplitudes-correct p z x hp hx agrees ph xh k)))
      switch : (z * x i + y * v) - y * v ≈ z * x i
      switch = trans (+-assoc _ _ _) (trans (+-cong refl (-‿inverseʳ _)) (+-identityʳ _))
