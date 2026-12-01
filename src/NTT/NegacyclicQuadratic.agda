{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.NegacyclicQuadratic (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where
open CommutativeRing R
open import NTT.QuadraticPair using (Pair; pair)
open import Data.Product using (_,_)
import Data.Vec.Base as V
import Data.Fin.Base as Fin
import Polynomial.Negacyclic R nf nf-correct as P
import NTT.QuadraticRing R _≈?_ (- 1#) as Q
import Algebra.Properties.Group as GP
import Algebra.Properties.Ring as RP
module Group = GP +-group
module Ring = RP ring

vec : Carrier → Carrier → P.Poly 2
vec a b = a V.∷ b V.∷ V.[]
conv₀ : ∀ a b c d → P.convolution (vec a b) (vec c d) 0 ≈ a * c
conv₀ a b c d = trans (+-cong refl (+-identityʳ 0#)) (+-identityʳ (a * c))
conv₁ : ∀ a b c d → P.convolution (vec a b) (vec c d) 1 ≈ (a * d) + (b * c)
conv₁ a b c d = +-cong refl (+-identityʳ (b * c))
conv₂ : ∀ a b c d → P.convolution (vec a b) (vec c d) 2 ≈ b * d
conv₂ a b c d = trans (+-identityˡ ((b * d) + 0#)) (+-identityʳ (b * d))
conv₃ : ∀ a b c d → P.convolution (vec a b) (vec c d) 3 ≈ 0#
conv₃ a b c d = trans (+-identityˡ (0# + 0#)) (+-identityʳ 0#)

negacyclic-two-is-quadratic : ∀ a b c d →
  Q._≈Q_ (pair (V.lookup (P.mul (vec a b) (vec c d)) Fin.zero)
                 (V.lookup (P.mul (vec a b) (vec c d)) (Fin.suc Fin.zero)))
         (Q._*Q_ (pair a b) (pair c d))
negacyclic-two-is-quadratic a b c d =
  trans (P.mul-coefficient (vec a b) (vec c d) Fin.zero)
    (trans (+-cong (conv₀ a b c d) (-‿cong (conv₂ a b c d)))
      (+-cong refl (sym (Ring.-1*x≈-x (b * d))))) ,
  trans (P.mul-coefficient (vec a b) (vec c d) (Fin.suc Fin.zero))
    (trans (+-cong (conv₁ a b c d) (-‿cong (conv₃ a b c d)))
      (trans (+-cong refl Group.ε⁻¹≈ε) (+-identityʳ ((a * d) + (b * c)))))
