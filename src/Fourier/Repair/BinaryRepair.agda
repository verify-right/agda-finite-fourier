{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/BinaryRepair.agda.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Repair.BinaryRepair (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Integer.Base using (ℤ)
open import Data.Bool.Base using (Bool; _xor_)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; lookup)
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Fourier.Repair.Binary R using (module Queries; sign; predict; predict-correct; phase; square-sign)
open import Fourier.Repair.Prediction R using (count; Offset)
open import Fourier.Repair.Checks R using (Selection; Off; end; take; skip; selected)
open import Fourier.Duality R using (LinearEquivalence; Signal; module Linear; module LinearEquivalence)
import Fourier.Repair.Local R as L
import Fourier.Repair.Program R as P
import Polynomial.Newton R as Newton
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M

private
  map-off : ∀ {j w} (q : Selection j w) {A B : Fin w → Set} →
    (∀ i → A i → B i) → Off q A → Off q B
  map-off end f p = tt
  map-off (skip q) f (v , rest) = f F.zero v , map-off q (λ i → f (F.suc i)) rest
  map-off (take q) f rest = map-off q (λ i → f (F.suc i)) rest

  phase-square : ∀ {m} (ks : Vec Bool m) → phase ks * phase ks ≈ 1#
  phase-square [] = *-identityˡ _
  phase-square (k ∷ ks) = trans (M.medial _ _ _ _) (trans (*-cong (square-sign k) (phase-square ks)) (*-identityˡ _))

module Product {n w m s} (basis : LinearEquivalence n) (half : Carrier) (unit : half * (1# + 1#) ≈ 1#)
  (nodes : Vec Carrier w) (β : Fin w → Vec Bool m) (lo : ℤ) (d : ℕ)
  (qs : Vec (Signal n → Signal n) m) (ks : Vec (Fin n → Bool) m) where
  module Q = Queries basis half unit
  open LinearEquivalence basis
  open P.Coordinates basis using (Batch)
  bits = Q.values ks
  p = λ ν i → predict (β i) (bits ν) lo d
  z = λ ν → phase (bits ν)
  predict-rows : Batch w → Batch w
  predict-rows X i = Q.predictor (β i) lo d qs (X i)

  record Window (ν : Fin n) : Set where
    field
      size : ℕ
      rows : Selection size w
      budget : size ≤ s
      gaps : Newton.Units (selected rows nodes)
      inside : Off rows (λ i → Σ ℕ (λ h → Offset lo (count (zipWith _xor_ (β i) (bits ν))) h × (h ≤ d)))

  module With (window : ∀ ν → Window ν) where
    private
      exceptions : Fin n → L.At.Exceptions {s = s} nodes
      exceptions ν = record { count = size ; rows = rows ; fits = budget ; units = gaps }
        where open Window (window ν)
      agrees : ∀ ν → Off (Window.rows (window ν)) (λ i → p ν i ≈ z ν)
      agrees ν = map-off rows (λ i → λ { (h , off , le) → predict-correct (β i) (bits ν) lo d h off le }) inside
        where open Window (window ν)
    module Ordinary = P.Coordinates.Repair basis nodes 2 half predict-rows p z exceptions

    apply-all : Batch w → Batch w
    apply-all X = Ordinary.Run.output X

    -- Compare with the composition of the actual query operators on every
    -- independent row. The only semantic premise is their common eigenbasis.
    sequence : ∀ {l} → Vec (Signal n → Signal n) l → Signal n → Signal n
    sequence [] x = x
    sequence (q ∷ rest) x = q (sequence rest x)

    correct : (∀ j x ν → to (lookup qs j x) ν ≈ sign (lookup ks j ν) * to x ν) →
      ∀ X i a → apply-all X i a ≈ sequence qs (X i) a
    correct diag X i a = trans (H.exact i a)
      (trans (Linear.respects from-linear _ _ (λ ν → sym (seq-law qs ks diag (X i) ν)) a) (left (sequence qs (X i)) a))
      where
      un = trans (*-cong refl (+-cong refl (+-identityʳ 1#))) unit
      root = λ ν → trans (*-cong refl (*-identityʳ _)) (phase-square (bits ν))
      module H = Ordinary.Run.Proof X un root (λ Y j → Q.diagonal (β j) lo d qs ks diag (Y j)) agrees
      seq-law : ∀ {l} (ops : Vec (Signal n → Signal n) l) eig →
        (∀ j x ν → to (lookup ops j x) ν ≈ sign (lookup eig j ν) * to x ν) →
        ∀ x ν → to (sequence ops x) ν ≈ phase (Q.values eig ν) * to x ν
      seq-law [] [] eq x ν = sym (*-identityˡ _)
      seq-law (op ∷ ops) (k ∷ eig) eq x ν = trans (eq F.zero (sequence ops x) ν)
        (trans (*-cong refl (seq-law ops eig (λ j → eq (F.suc j)) x ν)) (sym (*-assoc _ _ _)))
