{-# OPTIONS --safe --without-K #-}
-- Kernel-checked finite decisions involve only public twiddles and block
-- addresses. The input polynomials never enter a finite enumeration.
module NTT.Radix2Certificates where

open import Data.Nat.Base using (ℕ; zero; suc; _*_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product.Base using (proj₁; proj₂; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (Dec; yes; map′; _×-dec_)
open import NTT.Radix2Index
open import Modular.Base using (normalize; negative)
import Modular.Ring
import NTT.Radix2Layers
import NTT.Radix2Inverse
import NTT.Radix2Evaluation

allPaths? : ∀ k {P : Path k → Set} → (∀ p → Dec (P p)) → Dec (∀ p → P p)
allPaths? zero test = map′ (λ v → λ { top → v }) (λ h → h top) (test top)
allPaths? (suc k) test = map′
  (λ pair → λ { (lo p) → proj₁ pair p ; (hi p) → proj₂ pair p })
  (λ h → (λ p → h (lo p)) , (λ p → h (hi p)))
  (allPaths? k (λ p → test (lo p)) ×-dec allPaths? k (λ p → test (hi p)))

module Table (m b : ℕ) (entry : ℕ → ℕ) where
  module F = Modular.Ring m
  tw rev : ∀ {k} → Path k → ℕ
  tw p = entry (forwardIndex p)
  rev p = entry (reverseIndex p)
  module L = NTT.Radix2Layers F.commutativeRing (normalize m) b tw rev
  module I = NTT.Radix2Inverse F.commutativeRing (normalize m) F.remainder-idem b tw rev
  module E = NTT.Radix2Evaluation F.commutativeRing (normalize m) F.remainder-idem b tw rev

  roots? : ∀ k h → Dec (E.RootSchedule k h)
  roots? k zero = yes tt
  roots? k (suc h) =
    allPaths? (suc k) (λ p → normalize m (L.factorValue p * L.factorValue p)
                            ≟ normalize m (L.factorValue (E.parent p)))
    ×-dec roots? (suc k) h

  inverses? : ∀ k h → Dec (I.InverseSchedule k h)
  inverses? k zero = yes tt
  inverses? k (suc h) =
    allPaths? k (λ p → normalize m (rev p * tw p) ≟ normalize m (negative m 1))
    ×-dec inverses? (suc k) h

