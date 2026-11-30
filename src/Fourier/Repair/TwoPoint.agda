{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/TwoPoint.agda.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Repair.TwoPoint (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Fourier.Duality R using (Linear; LinearEquivalence; matrix-linear; module Linear)
open import Fourier.Inversion R using (transform)
open import Fourier.Two R using (K; two; inversion)
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M

basis : (half : Carrier) → half * two ≈ 1# → LinearEquivalence 2
basis half unit = record
  { to = transform K ; from = λ f i → half * transform K f i
  ; to-linear = matrix-linear K ; from-linear = inverse-linear
  ; left = inversion half unit
  ; right = λ f i → trans (Linear.scales (matrix-linear K) half (transform K f) i) (inversion half unit f i) }
  where
  inverse-linear : Linear (λ f i → half * transform K f i)
  Linear.respects inverse-linear f g eq i = *-cong refl (Linear.respects (matrix-linear K) f g eq i)
  Linear.adds inverse-linear f g i = trans (*-cong refl (Linear.adds (matrix-linear K) f g i)) (distribˡ half _ _)
  Linear.scales inverse-linear c f i = trans (*-cong refl (Linear.scales (matrix-linear K) c f i)) (M.x∙yz≈y∙xz half c _)
