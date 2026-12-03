{-# OPTIONS --safe --cubical-compatible #-}
-- Selector identities for two orthogonal idempotents in any ring.
-- With σ = E₊ - E₋:  σ² = E₊ + E₋,  σ² + σ = 2E₊,  σ² - σ = 2E₋.
-- If x commutes with E₊ and E₋, then Z = xσ satisfies
--   Z² + xZ = 2x²E₊  and  Z² - xZ = 2x²E₋.
-- The ring need not be commutative.
open import Algebra.Bundles using (Ring)
module Algebra.Selectors {c ℓ} (R : Ring c ℓ) where

open Ring R
import Algebra.Properties.Ring R as RP
import Algebra.Properties.AbelianGroup +-abelianGroup as G
open import Relation.Binary.Reasoning.Setoid setoid

record Orthogonal (E₊ E₋ : Carrier) : Set ℓ where
  field
    idem₊ : E₊ * E₊ ≈ E₊
    idem₋ : E₋ * E₋ ≈ E₋
    zero₊₋ : E₊ * E₋ ≈ 0#
    zero₋₊ : E₋ * E₊ ≈ 0#

module _ {E₊ E₋} (o : Orthogonal E₊ E₋) where
  open Orthogonal o

  σ : Carrier
  σ = E₊ - E₋

  σE₊ : σ * E₊ ≈ E₊
  σE₊ = begin
    (E₊ - E₋) * E₊          ≈⟨ distribʳ E₊ E₊ (- E₋) ⟩
    E₊ * E₊ + (- E₋) * E₊   ≈⟨ +-cong idem₊ (sym (RP.-‿distribˡ-* E₋ E₊)) ⟩
    E₊ + - (E₋ * E₊)        ≈⟨ +-cong refl (trans (-‿cong zero₋₊) G.ε⁻¹≈ε) ⟩
    E₊ + 0#                 ≈⟨ +-identityʳ E₊ ⟩
    E₊                      ∎

  σE₋ : σ * E₋ ≈ - E₋
  σE₋ = begin
    (E₊ - E₋) * E₋          ≈⟨ distribʳ E₋ E₊ (- E₋) ⟩
    E₊ * E₋ + (- E₋) * E₋   ≈⟨ +-cong zero₊₋ (sym (RP.-‿distribˡ-* E₋ E₋)) ⟩
    0# + - (E₋ * E₋)        ≈⟨ +-identityˡ _ ⟩
    - (E₋ * E₋)             ≈⟨ -‿cong idem₋ ⟩
    - E₋                    ∎

  σ-square : σ * σ ≈ E₊ + E₋
  σ-square = begin
    σ * (E₊ - E₋)           ≈⟨ distribˡ σ E₊ (- E₋) ⟩
    σ * E₊ + σ * (- E₋)     ≈⟨ +-cong σE₊ (sym (RP.-‿distribʳ-* σ E₋)) ⟩
    E₊ + - (σ * E₋)         ≈⟨ +-cong refl (trans (-‿cong σE₋) (RP.-‿involutive E₋)) ⟩
    E₊ + E₋                 ∎

  select₊ : σ * σ + σ ≈ E₊ + E₊
  select₊ = begin
    σ * σ + σ               ≈⟨ +-cong σ-square refl ⟩
    (E₊ + E₋) + (E₊ - E₋)   ≈⟨ +-assoc E₊ E₋ _ ⟩
    E₊ + (E₋ + (E₊ - E₋))   ≈⟨ +-cong refl (trans (+-comm E₋ _) (trans (+-assoc E₊ (- E₋) E₋)
                                 (trans (+-cong refl (-‿inverseˡ E₋)) (+-identityʳ E₊)))) ⟩
    E₊ + E₊                 ∎

  select₋ : σ * σ - σ ≈ E₋ + E₋
  select₋ = begin
    σ * σ - σ               ≈⟨ +-cong σ-square (RP.-‿anti-homo-+ E₊ (- E₋)) ⟩
    (E₊ + E₋) + (- - E₋ + - E₊)
                            ≈⟨ +-cong refl (+-cong (RP.-‿involutive E₋) refl) ⟩
    (E₊ + E₋) + (E₋ - E₊)   ≈⟨ +-cong (+-comm E₊ E₋) refl ⟩
    (E₋ + E₊) + (E₋ - E₊)   ≈⟨ +-assoc E₋ E₊ _ ⟩
    E₋ + (E₊ + (E₋ - E₊))   ≈⟨ +-cong refl (trans (+-comm E₊ _) (trans (+-assoc E₋ (- E₊) E₊)
                                 (trans (+-cong refl (-‿inverseˡ E₊)) (+-identityʳ E₋)))) ⟩
    E₋ + E₋                 ∎

  -- Homogenized selectors: x commutes with E₊ and E₋, Z = xσ.
  module Homogeneous (x : Carrier) (x₊ : x * E₊ ≈ E₊ * x) (x₋ : x * E₋ ≈ E₋ * x) where

    Z : Carrier
    Z = x * σ

    σx : σ * x ≈ x * σ
    σx = begin
      (E₊ - E₋) * x           ≈⟨ distribʳ x E₊ (- E₋) ⟩
      E₊ * x + (- E₋) * x     ≈⟨ +-cong (sym x₊) (trans (sym (RP.-‿distribˡ-* E₋ x))
                                   (trans (-‿cong (sym x₋)) (RP.-‿distribʳ-* x E₋))) ⟩
      x * E₊ + x * (- E₋)     ≈⟨ distribˡ x E₊ (- E₋) ⟨
      x * σ                   ∎

    -- Z² = x²σ² and xZ = x²σ.
    Z-square : Z * Z ≈ (x * x) * (σ * σ)
    Z-square = begin
      (x * σ) * (x * σ)       ≈⟨ *-assoc x σ _ ⟩
      x * (σ * (x * σ))       ≈⟨ *-cong refl (sym (*-assoc σ x σ)) ⟩
      x * ((σ * x) * σ)       ≈⟨ *-cong refl (*-cong σx refl) ⟩
      x * ((x * σ) * σ)       ≈⟨ *-cong refl (*-assoc x σ σ) ⟩
      x * (x * (σ * σ))       ≈⟨ *-assoc x x _ ⟨
      (x * x) * (σ * σ)       ∎

    homogeneous₊ : Z * Z + x * Z ≈ (x * x) * (E₊ + E₊)
    homogeneous₊ = begin
      Z * Z + x * Z                   ≈⟨ +-cong Z-square (sym (*-assoc x x σ)) ⟩
      (x * x) * (σ * σ) + (x * x) * σ ≈⟨ distribˡ (x * x) _ σ ⟨
      (x * x) * (σ * σ + σ)           ≈⟨ *-cong refl select₊ ⟩
      (x * x) * (E₊ + E₊)             ∎

    homogeneous₋ : Z * Z - x * Z ≈ (x * x) * (E₋ + E₋)
    homogeneous₋ = begin
      Z * Z - x * Z                     ≈⟨ +-cong Z-square (-‿cong (sym (*-assoc x x σ))) ⟩
      (x * x) * (σ * σ) - (x * x) * σ   ≈⟨ +-cong refl (RP.-‿distribʳ-* (x * x) σ) ⟩
      (x * x) * (σ * σ) + (x * x) * (- σ) ≈⟨ distribˡ (x * x) _ (- σ) ⟨
      (x * x) * (σ * σ - σ)             ≈⟨ *-cong refl select₋ ⟩
      (x * x) * (E₋ + E₋)               ∎
