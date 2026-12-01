{-# OPTIONS --safe --without-K #-}
-- Polynomial meaning of each butterfly branch in a quadratic extension.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticButterflyEvaluation (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Agda.Builtin.Nat using (Nat) renaming (_*_ to _*ℕ_)
open import Data.Product using (_,_; proj₁; proj₂)
import Data.Vec.Base as V
import Algebra.Properties.Group +-group as Group
import NTT.QuadraticRing R _≈?_ w as Q
module QR = CommutativeRing Q.commutativeRingQ
import Order.Period *-monoid as BP
import NTT.QuadraticPower R _≈?_ w as QP
import Polynomial.Negacyclic Q.commutativeRingQ (λ x → x) (λ x → QR.refl {x = x}) as VT
import NTT.VectorButterflyEvaluation R nf nf-correct as BV

base-cong : ∀ {a b} → a ≈ b → Q._≈Q_ (QP.base a) (QP.base b)
base-cong h = h , refl
base-add : ∀ a b → Q._≈Q_ (QP.base (a + b)) (Q._+Q_ (QP.base a) (QP.base b))
base-add a b = refl , sym (+-identityˡ 0#)
base-mul : ∀ a b → Q._≈Q_ (QP.base (a * b)) (Q._*Q_ (QP.base a) (QP.base b))
base-mul a b = QR.sym {x = Q._*Q_ (QP.base a) (QP.base b)} {y = QP.base (a * b)} (QP.base-mul a b)
base-neg : ∀ a → Q._≈Q_ (QP.base (- a)) (Q.neg (QP.base a))
base-neg a = refl , sym Group.ε⁻¹≈ε

import NTT.MappedButterflyEvaluation R Q.commutativeRingQ nf nf-correct
  QP.base base-cong base-add base-mul base-neg as MB

positive-root : ∀ {n} z (as bs : V.Vec Carrier (n *ℕ 2)) →
  BP._^_ w n ≈ z →
  Q._≈Q_ (VT.eval (V.map QP.base (BV.plus z as bs)) QP.u)
    (VT.eval (V.map QP.base as V.++ V.map QP.base bs) QP.u)
positive-root {n} z as bs root = MB.positive-root z as bs QP.u
  (Q.transQ (QP.u-even-power n) (base-cong root))

negative-root : ∀ {n} z (as bs : V.Vec Carrier (n *ℕ 2)) →
  BP._^_ w n ≈ (- z) →
  Q._≈Q_ (VT.eval (V.map QP.base (BV.minus z as bs)) QP.u)
    (VT.eval (V.map QP.base as V.++ V.map QP.base bs) QP.u)
negative-root {n} z as bs root = MB.negative-root z as bs QP.u
  (Q.transQ (QP.u-even-power n) (Q.transQ (base-cong root) (base-neg z)))
