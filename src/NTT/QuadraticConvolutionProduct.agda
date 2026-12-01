{-# OPTIONS --safe --without-K #-}
-- Full negacyclic product/residue homomorphism in a quadratic ring.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticConvolutionProduct (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where
open CommutativeRing R
open import Agda.Builtin.Nat using (Nat) renaming (_*_ to _*ℕ_)
open import Data.Product using (_,_; proj₁; proj₂)
open import Algebra.Bundles using (Ring)
open import Algebra.Morphism.Structures using (IsRingWithoutOneHomomorphism)
import Data.Vec.Base as V
import NTT.QuadraticRing R _≈?_ w as Q
module QR = CommutativeRing Q.commutativeRingQ
import Order.Period *-monoid as BP
import Polynomial.Negacyclic R nf nf-correct as P
import Polynomial.Negacyclic R nf nf-correct as Conv
import NTT.QuadraticPower R _≈?_ w as QP
import NTT.QuadraticHorner R _≈?_ w nf nf-correct as H
import NTT.QuadraticVectorEvaluation R _≈?_ w nf nf-correct as QV
import NTT.QuadraticConvolutionFold R _≈?_ w nf nf-correct as Fold
import NTT.QuadraticButterflyEvaluation R _≈?_ w nf nf-correct as Embed
import Polynomial.Negacyclic Q.commutativeRingQ (λ x → x) (λ x → QR.refl {x = x}) as VT
-- a ↦ a + 0·u is a homomorphism R → R[u]/(u² − w) of rings without one.
base-hom : IsRingWithoutOneHomomorphism (Ring.rawRingWithoutOne ring)
  (Ring.rawRingWithoutOne (CommutativeRing.ring Q.commutativeRingQ)) QP.base
base-hom = record
  { +-isGroupHomomorphism = record
    { isMonoidHomomorphism = record
      { isMagmaHomomorphism = record
        { isRelHomomorphism = record { cong = Embed.base-cong }
        ; homo = Embed.base-add }
      ; ε-homo = refl , refl }
    ; ⁻¹-homo = Embed.base-neg }
  ; *-homo = Embed.base-mul }

import Polynomial.Projection R Q.commutativeRingQ nf nf-correct QP.base base-hom as Mapped

residue-product : ∀ {n} (a b : P.Poly (n *ℕ 2)) → BP._^_ w n ≈ (- 1#) →
  Q._≈Q_ (H.residue {n = n} (P.mul a b))
    (Q._*Q_ (H.residue {n = n} a) (H.residue {n = n} b))
residue-product {n} a b root =
  Q.transQ
    {a = H.residue {n = n} (P.mul a b)}
    {b = VT.eval (V.map H.base (Conv.low a b) V.++ V.map H.base (Conv.high a b)) H.u}
    {c = Q._*Q_ (H.residue {n = n} a) (H.residue {n = n} b)}
    (Fold.residue-mul-fold {n = n} a b root)
    (Q.transQ
      {a = VT.eval (V.map H.base (Conv.low a b) V.++ V.map H.base (Conv.high a b)) H.u}
      {b = Q._*Q_ (VT.eval (V.map H.base a) H.u) (VT.eval (V.map H.base b) H.u)}
      {c = Q._*Q_ (H.residue {n = n} a) (H.residue {n = n} b)}
      (Mapped.split-map-eval a b H.u)
      (Q.mul-cong
        (sym (proj₁ (QV.residue-vector {n = n} a)) , sym (proj₂ (QV.residue-vector {n = n} a)))
        (sym (proj₁ (QV.residue-vector {n = n} b)) , sym (proj₂ (QV.residue-vector {n = n} b)))))
