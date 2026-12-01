{-# OPTIONS --safe --without-K #-}
-- A two-coefficient vector evaluates to the corresponding quadratic pair.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticPairEvaluation (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where
open CommutativeRing R
open import Data.Product using (_,_)
open import NTT.QuadraticPair using (pair)
import Data.Vec.Base as V
import NTT.QuadraticRing R _≈?_ w as Q
module QR = CommutativeRing Q.commutativeRingQ
import NTT.QuadraticHorner R _≈?_ w nf nf-correct as H
import Polynomial.Negacyclic Q.commutativeRingQ (λ x → x) (λ x → QR.refl {x = x}) as VT

eval-pair : ∀ a b → Q._≈Q_
  (VT.eval (V.map H.base (a V.∷ b V.∷ V.[])) H.u) (pair a b)
eval-pair a b = Q.transQ (H.half-step a b 0# 0#)
  (trans (+-cong refl (zeroʳ w)) (+-identityʳ a) ,
   trans (+-cong refl (zeroʳ w)) (+-identityʳ b))
