{-# OPTIONS --safe --without-K #-}
-- Proof-theoretic sealing only: this relation is exactly quadratic equality.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticOpaque (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R) where
import NTT.QuadraticRing R _≈?_ w as Q
infix 4 _≈o_
abstract
  _≈o_ : Q.K → Q.K → Set
  a ≈o b = Q._≈Q_ a b
  pack : ∀ {a b} → Q._≈Q_ a b → a ≈o b
  pack h = h
  unpack : ∀ {a b} → a ≈o b → Q._≈Q_ a b
  unpack h = h
