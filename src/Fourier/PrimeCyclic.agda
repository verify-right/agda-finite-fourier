{-# OPTIONS --safe --without-K #-}
-- Cyclic Fourier inversion over the prime field ℤ/pℤ, p = s + 2.
--
-- A prime field has no zero divisors, so every nonzero coefficient is
-- regular, and the length m + 1 is invertible when it is nonzero mod p.
-- Given a root q of exact order m + 1, Root.cyclic-inversion applies.
open import Data.Nat.Base using (ℕ)
open import Modular.Base using (modulus)
open import Data.Nat.Primality using (Prime)
module Fourier.PrimeCyclic (s : ℕ) (prime : Prime (modulus s)) (m : ℕ) where

import Modular.Ring s as R
import Prime.Field s prime as Field
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Nullary.Negation using (¬_)
open import Fourier.CyclicGroup m using (p)
open import Fourier.Cyclic R.commutativeRing m
open import Fourier.Characters R.commutativeRing
open import Fourier.Duality R.commutativeRing
open import Fourier.Separation R.commutativeRing
open import Algebra.Bundles using (CommutativeRing)
import Order.Period (CommutativeRing.*-monoid R.commutativeRing) as O
import Relation.Binary.PropositionalEquality as E
import Data.Nat.Properties as NP

regular : NonzeroRegular
regular d nz x dx with Field.no-zero-divisors d x dx
... | inj₁ d0 = ⊥-elim (nz d0)
... | inj₂ x0 = x0

inversion : ∀ q (period : O.Period q p) → Root.Exact q period →
  ¬ (order p R.≈ 0) → LinearEquivalence p
inversion q period exact len = Root.cyclic-inversion q period exact regular u
  (E.trans (E.cong R.normalize (NP.*-comm u (order p))) (proj₂ cert))
  where
  cert = Field.nonzero-inverse (order p) len
  u = proj₁ cert
