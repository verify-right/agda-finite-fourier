{-# OPTIONS --safe --without-K #-}
module NTT.QuadraticPair where

-- Coefficients in the ordered basis (1,u); u² = w.
record Pair (F : Set) : Set where
  constructor pair
  field
    real imag : F
open Pair public

addQ : {F : Set} → (F → F → F) → Pair F → Pair F → Pair F
addQ add (pair a b) (pair c d) = pair (add a c) (add b d)

negQ : {F : Set} → (F → F) → Pair F → Pair F
negQ neg (pair a b) = pair (neg a) (neg b)

mulQ : {F : Set} → (F → F → F) → (F → F → F) → F → Pair F → Pair F → Pair F
mulQ add mul w (pair a b) (pair c d) = pair
  (add (mul a c) (mul w (mul b d))) (add (mul a d) (mul b c))

mapQ : {F : Set} → (F → F) → Pair F → Pair F
mapQ f (pair a b) = pair (f a) (f b)
