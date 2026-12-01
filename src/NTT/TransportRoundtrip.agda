{-# OPTIONS --safe --without-K #-}
module NTT.TransportRoundtrip {A : Set} (_≈_ : A → A → Set) where
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
transport-roundtrip : (F I f i p : A → A) →
  ((x : A) → F x ≡ f x) → ((x : A) → I x ≡ i x) →
  ((x : A) → I (F x) ≈ p x) → (x : A) → i (f x) ≈ p x
transport-roundtrip F I f i p f≡ i≡ roundtrip x =
  subst (λ v → v ≈ p x) (i≡ (f x))
    (subst (λ v → I v ≈ p x) (f≡ x) (roundtrip x))
