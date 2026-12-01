{-# OPTIONS --safe --without-K #-}
-- Compose inverse-up-to-a-common-scale layers without expanding their data.
module NTT.RoundtripChain
  (A : Set) (_≈_ : A → A → Set)
  (refl≈ : ∀ x → x ≈ x)
  (trans≈ : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z)
  (scale : A → A)
  (scale-cong : ∀ {x y} → x ≈ y → scale x ≈ scale y) where

open import Agda.Builtin.Nat using (Nat; zero; suc)

iter : Nat → A → A
iter zero x = x
iter (suc n) x = iter n (scale x)

iter-cong : ∀ n {x y} → x ≈ y → iter n x ≈ iter n y
iter-cong zero h = h
iter-cong (suc n) h = iter-cong n (scale-cong h)

record Layer : Set where
  field
    fwd inv : A → A
    inv-cong : ∀ {x y} → x ≈ y → inv x ≈ inv y
    inv-scale : ∀ x → inv (scale x) ≈ scale (inv x)
    roundtrip : ∀ x → inv (fwd x) ≈ scale x
open Layer

inv-iter : (l : Layer) (n : Nat) (x : A) → inv l (iter n x) ≈ iter n (inv l x)
inv-iter l zero x = refl≈ (inv l x)
inv-iter l (suc n) x = trans≈ (inv-iter l n (scale x)) (iter-cong n (inv-scale l x))

infixr 5 _∷_
data Chain : Set where
  empty : Chain
  _∷_ : Layer → Chain → Chain

length : Chain → Nat
length empty = zero
length (_ ∷ rest) = suc (length rest)
forward : Chain → A → A
forward empty x = x
forward (l ∷ rest) x = forward rest (fwd l x)
backward : Chain → A → A
backward empty x = x
backward (l ∷ rest) x = inv l (backward rest x)

roundtrip-chain : (layers : Chain) (x : A) →
  backward layers (forward layers x) ≈ iter (length layers) x
roundtrip-chain empty x = refl≈ x
roundtrip-chain (l ∷ rest) x =
  trans≈ (inv-cong l (roundtrip-chain rest (fwd l x)))
    (trans≈ (inv-iter l (length rest) (fwd l x)) (iter-cong (length rest) (roundtrip l x)))
