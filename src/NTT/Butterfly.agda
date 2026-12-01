{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.Butterfly (R : CommutativeRing 0ℓ 0ℓ) where
open CommutativeRing R
open import NTT.QuadraticPair using (Pair; pair)
open import Data.Product using (_×_; _,_)
import Algebra.Properties.CommutativeSemigroup as CS
import Algebra.Properties.AbelianGroup as AG
import Algebra.Properties.Ring as RingProps
module Add = CS +-commutativeSemigroup
module Group = AG +-abelianGroup
module RP = RingProps ring

forward : Carrier → Pair Carrier → Pair Carrier
forward z (pair a b) = pair (a + z * b) (a + (- (z * b)))
inverseUnscaled : Carrier → Pair Carrier → Pair Carrier
inverseUnscaled zi (pair u v) = pair (u + v) (zi * (v + (- u)))
infix 4 _≈pair_
_≈pair_ : Pair Carrier → Pair Carrier → Set
pair a b ≈pair pair c d = (a ≈ c) × (b ≈ d)

sum-cancel : ∀ a t → (a + t) + (a + (- t)) ≈ a + a
sum-cancel a t = trans (Add.interchange a t a (- t))
  (trans (+-cong refl (-‿inverseʳ t)) (+-identityʳ (a + a)))
cross-difference : ∀ a t → (a + (- t)) + (- (a + t)) ≈ (- t) + (- t)
cross-difference a t = trans (+-cong refl (sym (Group.⁻¹-∙-comm a t)))
  (trans (Add.interchange a (- t) (- a) (- t))
    (trans (+-cong (-‿inverseʳ a) refl) (+-identityˡ ((- t) + (- t)))))
inverse-times : ∀ z zi b → zi * z ≈ (- 1#) → zi * (- (z * b)) ≈ b
inverse-times z zi b inverse = trans (sym (RP.-‿distribʳ-* zi (z * b)))
  (trans (-‿cong (sym (*-assoc zi z b)))
  (trans (-‿cong (*-cong inverse refl))
  (trans (-‿cong (RP.-1*x≈-x b)) (RP.-‿involutive b))))
butterfly-roundtrip : ∀ z zi a b → zi * z ≈ (- 1#) →
  inverseUnscaled zi (forward z (pair a b)) ≈pair pair (a + a) (b + b)
butterfly-roundtrip z zi a b inverse = sum-cancel a (z * b) ,
  trans (*-cong refl (cross-difference a (z * b)))
    (trans (distribˡ zi (- (z * b)) (- (z * b)))
      (+-cong (inverse-times z zi b inverse) (inverse-times z zi b inverse)))
