{-# OPTIONS --safe --without-K #-}
-- The pairwise Horner presentation and ordinary vector evaluation agree.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticVectorEvaluation (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_*_ to _*ℕ_)
open import Data.Product using (_,_)
import Data.Vec.Base as V
import NTT.QuadraticRing R _≈?_ w as Q
module QR = CommutativeRing Q.commutativeRingQ
import NTT.DensePolynomial Q.commutativeRingQ as P
import NTT.QuadraticHorner R _≈?_ w nf nf-correct as H
import Polynomial.Negacyclic Q.commutativeRingQ (λ x → x) (λ x → QR.refl) as VT

poly-eval-vector : ∀ {n} (xs : V.Vec Carrier (n *ℕ 2)) →
  Q._≈Q_ (P.eval (H.toPoly {n = n} xs) H.u) (VT.eval (V.map H.base xs) H.u)
poly-eval-vector {zero} V.[] = refl , refl
poly-eval-vector {suc n} (a V.∷ b V.∷ xs) =
  Q.add-cong (refl , refl) (Q.mul-cong (refl , refl)
    (Q.add-cong (refl , refl) (Q.mul-cong (refl , refl) (poly-eval-vector {n = n} xs))))

residue-vector : ∀ {n} (xs : V.Vec Carrier (n *ℕ 2)) →
  Q._≈Q_ (H.residue {n = n} xs) (VT.eval (V.map H.base xs) H.u)
residue-vector {n} xs = Q.transQ (H.residue-eval {n = n} xs) (poly-eval-vector {n = n} xs)
