{-# OPTIONS --safe --without-K #-}
-- Negacyclic multiplication evaluated in a quadratic extension.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticConvolutionFold (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Agda.Builtin.Nat using (Nat) renaming (_*_ to _*ℕ_)
open import Data.Product using (_,_)
import Data.Vec.Base as V
import Algebra.Properties.Group +-group as Group
import NTT.QuadraticRing R _≈?_ w as Q
module QR = CommutativeRing Q.commutativeRingQ
import Order.Period *-monoid as BasePow
import Polynomial.Negacyclic R nf nf-correct as P
import Polynomial.Negacyclic R nf nf-correct as Conv
import NTT.QuadraticHorner R _≈?_ w nf nf-correct as H
import NTT.QuadraticVectorEvaluation R _≈?_ w nf nf-correct as QV
import NTT.QuadraticNegacyclic R _≈?_ w as QN
import Polynomial.Negacyclic Q.commutativeRingQ (λ x → x) (λ x → QR.refl) as VT

base-cong : ∀ {a b} → a ≈ b → Q._≈Q_ (H.base a) (H.base b)
base-cong h = h , refl
base-sub : ∀ a b → Q._≈Q_ (H.base (a + (- b))) (Q._+Q_ (H.base a) (Q.neg (H.base b)))
base-sub a b = refl , sym (trans (+-cong refl Group.ε⁻¹≈ε) (+-identityʳ 0#))

import NTT.MappedConvolutionFold R Q.commutativeRingQ nf nf-correct H.base base-cong base-sub as Mapped

-- The residue of the implemented negacyclic product equals evaluation of
-- its unreduced full convolution at the quadratic generator.
residue-mul-fold : ∀ {n} (a b : P.Poly (n *ℕ 2)) →
  BasePow._^_ w n ≈ (- 1#) →
  Q._≈Q_ (H.residue {n = n} (P.mul a b))
    (VT.eval (V.map H.base (Conv.low a b) V.++ V.map H.base (Conv.high a b)) H.u)
residue-mul-fold {n} a b root =
  Q.transQ
    {a = H.residue {n = n} (P.mul a b)}
    {b = VT.eval (V.map H.base (P.mul a b)) H.u}
    {c = VT.eval (V.map H.base (Conv.low a b) V.++ V.map H.base (Conv.high a b)) H.u}
    (QV.residue-vector {n = n} (P.mul a b))
    (Mapped.eval-mul-as-convolution a b H.u (QN.quadratic-even-root n root))
