{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/CyclicShift.agda.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base as N using (ℕ; suc)
module Fourier.Repair.CyclicShift (R : CommutativeRing 0ℓ 0ℓ) (m : ℕ) where

open CommutativeRing R
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Vec.Base using (Vec)
open import Fourier.CyclicGroup m using (p; I; _⊕_)
import Fourier.Cyclic R m as Cyclic
open import Fourier.Separation R using (NonzeroRegular)
open import Fourier.Characters R using (order)
open import Algebra.FiniteSums R using (sum-cong; delta; select)
open import Fourier.Inversion R using (transform)
open import Fourier.Convolution R using (convolution; convolution-hom)
open import Fourier.Duality R using (module LinearEquivalence; module Linear)
open import Fourier.Hermite R using (nat)
open import Fourier.Repair.Checks R using (Off)
import Fourier.Repair.Local R as L
import Fourier.Repair.Program R as P
import Algebra.FinitePowerOrder *-monoid as O
import Algebra.Properties.Monoid.Mult *-monoid as Pow

private
  order-nat : ∀ n → nat n ≈ order n
  order-nat N.zero = refl
  order-nat (suc n) = +-cong refl (order-nat n)

module Root (q : Carrier) (period : O.Period q p) where
  open Cyclic.Root q period
  module With (exact : Exact) (regular : NonzeroRegular) (u : Carrier) (unit : u * order p ≈ 1#) (t : I) where
    basis = cyclic-inversion exact regular u unit
    open LinearEquivalence basis
    open P.Coordinates basis using (Batch)
    z = λ ν → K ν t
    shift = convolution _⊕_ (delta t)

    shift-law : ∀ f ν → to (shift f) ν ≈ z ν * to f ν
    shift-law f ν = trans (convolution-hom _⊕_ K row-law (delta t) f ν)
      (*-cong (trans (sum-cong p _ _ (λ j → *-comm (K ν j) (delta t j))) (select p t (K ν))) refl)

    root-law : ∀ ν → O.Period (z ν) p
    root-law ν = trans (Pow.×-assocˡ q p k) (trans (Pow.×-congˡ (NP.*-comm p k)) (O.period-multiple q p period k))
      where k = toℕ ν N.* toℕ t

    module Repair {w s} (nodes : Vec Carrier w) (predict : Batch w → Batch w)
      (y : I → Fin w → Carrier) (bad : I → L.At.Exceptions {s = s} nodes)
      (diagonal : ∀ Y j ν → to (predict Y j) ν ≈ y ν j * to (Y j) ν)
      (agrees : ∀ ν → Off (L.At.Exceptions.rows (bad ν)) (λ j → y ν j ≈ z ν)) where
      module Run = P.Coordinates.Repair.Run basis nodes p u predict y z bad

      repair-shift : ∀ X j i → Run.output X j i ≈ shift (X j) i
      repair-shift X j i = trans (H.exact j i) (trans (Linear.respects from-linear _ _
        (λ ν → sym (shift-law (X j) ν)) i) (left (shift (X j)) i))
        where module H = Run.Proof X (trans (*-cong refl (order-nat p)) unit) root-law diagonal agrees
