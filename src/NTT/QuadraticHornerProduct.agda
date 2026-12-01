{-# OPTIONS --safe --without-K #-}
-- Evaluation of a dense product at the quadratic generator agrees with
-- multiplication of the separately computed pairwise Horner residues.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticHornerProduct (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Agda.Builtin.Nat using (Nat) renaming (_*_ to _*ℕ_)
open import Data.Product using (_,_; proj₁; proj₂)
import Data.Vec.Base as V
import NTT.QuadraticRing R _≈?_ w as Q
import NTT.DensePolynomialLaws Q.commutativeRingQ as P
import NTT.QuadraticHorner R _≈?_ w nf nf-correct as H

product-eval : ∀ {m n} (xs : V.Vec Carrier (m *ℕ 2)) (ys : V.Vec Carrier (n *ℕ 2)) →
  Q._≈Q_ (P.eval (P.mulP (H.toPoly {n = m} xs) (H.toPoly {n = n} ys)) H.u)
    (Q._*Q_ (H.residue {n = m} xs) (H.residue {n = n} ys))
product-eval {m} {n} xs ys =
  Q.transQ
    {a = P.eval (P.mulP (H.toPoly {n = m} xs) (H.toPoly {n = n} ys)) H.u}
    {b = Q._*Q_ (P.eval (H.toPoly {n = m} xs) H.u) (P.eval (H.toPoly {n = n} ys) H.u)}
    {c = Q._*Q_ (H.residue {n = m} xs) (H.residue {n = n} ys)}
    (P.mul-eval (H.toPoly {n = m} xs) (H.toPoly {n = n} ys) H.u)
    (Q.mul-cong
      (sym (proj₁ (H.residue-eval {n = m} xs)) , sym (proj₂ (H.residue-eval {n = m} xs)))
      (sym (proj₁ (H.residue-eval {n = n} ys)) , sym (proj₂ (H.residue-eval {n = n} ys))))
