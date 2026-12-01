{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticComponent (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x)
  (gamma : CommutativeRing.Carrier R) where

open CommutativeRing R
open import Data.Product using (_,_; proj₁; proj₂)
open import NTT.QuadraticPair using (Pair; pair)
import NTT.QuadraticRing R _≈?_ gamma as Q

baseCase : Pair Carrier → Pair Carrier → Pair Carrier
baseCase (pair a₀ a₁) (pair b₀ b₁) = pair
  (nf ((a₀ * b₀) + ((a₁ * b₁) * gamma)))
  (nf ((a₀ * b₁) + (a₁ * b₀)))

baseCase-correct : ∀ a b → Q._≈Q_ (baseCase a b) (Q._*Q_ a b)
baseCase-correct (pair a₀ a₁) (pair b₀ b₁) =
  trans (nf-correct _) (+-cong refl (*-comm (a₁ * b₁) gamma)) , nf-correct _

q-sym : ∀ {a b} → Q._≈Q_ a b → Q._≈Q_ b a
q-sym h = sym (proj₁ h) , sym (proj₂ h)

baseCase-cong : ∀ {a b c d} → Q._≈Q_ a b → Q._≈Q_ c d →
  Q._≈Q_ (baseCase a c) (baseCase b d)
baseCase-cong {a} {b} {c} {d} h k = Q.transQ (baseCase-correct a c)
  (Q.transQ (Q.mul-cong h k) (q-sym (baseCase-correct b d)))

baseCase-comm : ∀ a b → Q._≈Q_ (baseCase a b) (baseCase b a)
baseCase-comm a b = Q.transQ (baseCase-correct a b)
  (Q.transQ (Q.mul-comm a b) (q-sym (baseCase-correct b a)))

baseCase-assoc : ∀ a b c → Q._≈Q_ (baseCase (baseCase a b) c) (baseCase a (baseCase b c))
baseCase-assoc a b c = Q.transQ (baseCase-correct (baseCase a b) c)
  (Q.transQ (Q.mul-cong (baseCase-correct a b) (refl , refl))
  (Q.transQ (Q.mul-assoc a b c)
  (Q.transQ (Q.mul-cong (refl , refl) (q-sym (baseCase-correct b c)))
    (q-sym (baseCase-correct a (baseCase b c))))))
