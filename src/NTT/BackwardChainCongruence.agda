{-# OPTIONS --safe --without-K #-}
-- Every inverse chain preserves the relation preserved by its layers.
module NTT.BackwardChainCongruence
  (A : Set) (_≈_ : A → A → Set)
  (refl≈ : ∀ x → x ≈ x)
  (trans≈ : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z)
  (scale : A → A)
  (scale-cong : ∀ {x y} → x ≈ y → scale x ≈ scale y) where
import NTT.RoundtripChain A _≈_ refl≈ trans≈ scale scale-cong as Ch

backward-cong : (layers : Ch.Chain) → ∀ {x y} → x ≈ y → Ch.backward layers x ≈ Ch.backward layers y
backward-cong Ch.empty h = h
backward-cong (l Ch.∷ rest) {x} {y} h = Ch.Layer.inv-cong l
  {x = Ch.backward rest x} {y = Ch.backward rest y} (backward-cong rest {x = x} {y = y} h)
