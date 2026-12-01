{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.Radix2Local (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Data.Product.Base using (proj₁; proj₂; _×_; _,_)
import Algebra.Properties.CommutativeSemigroup as CS
import Algebra.Properties.AbelianGroup as AG
import Algebra.Properties.Ring as RP
import NTT.Butterfly R as B
module M = CS *-commutativeSemigroup
module G = AG +-abelianGroup
module P = RP ring

plus-correct : ∀ z a b → nf (a + nf (z * b)) ≈ (a + z * b)
plus-correct z a b = trans (correct _) (+-cong refl (correct _))

minus-correct : ∀ z a b → nf (a + (- nf (z * b))) ≈ (a + (- (z * b)))
minus-correct z a b = trans (correct _) (+-cong refl (-‿cong (correct _)))

swap-sign : ∀ u v → (- (u + (- v))) ≈ (v + (- u))
swap-sign u v = trans (sym (G.⁻¹-∙-comm u (- v)))
  (trans (+-cong refl (P.-‿involutive v)) (+-comm (- u) v))

-- Account for the location of the minus sign and both reductions in FIPS.
difference-correct : ∀ z u v → nf ((- z) * nf (u + (- v))) ≈ z * (v + (- u))
difference-correct z u v = trans (correct _)
  (trans (*-cong refl (correct _))
  (trans (sym (P.-‿distribˡ-* z (u + (- v))))
  (trans (P.-‿distribʳ-* z (u + (- v))) (*-cong refl (swap-sign u v)))))

double-scale : ∀ s a → s * (a + a) ≈ (s + s) * a
double-scale s a = trans (distribˡ s a a) (sym (distribʳ a s s))

-- Recover both input coefficients multiplied by the next layer's scale.
scaled-pair : ∀ z w s a b u v → w * z ≈ (- 1#) →
  u ≈ s * nf (a + nf (z * b)) → v ≈ s * nf (a + (- nf (z * b))) →
  (nf (u + v) ≈ (s + s) * a) × (nf ((- w) * nf (u + (- v))) ≈ (s + s) * b)
scaled-pair z w s a b u v inverse left right = lower , upper
  where
  x = a + z * b
  y = a + (- (z * b))
  lu = trans left (*-cong refl (plus-correct z a b))
  rv = trans right (*-cong refl (minus-correct z a b))
  cancel = B.butterfly-roundtrip z w a b inverse
  lower = trans (correct _) (trans (+-cong lu rv)
    (trans (sym (distribˡ s x y))
      (trans (*-cong refl (proj₁ cancel)) (double-scale s a))))
  upper = trans (difference-correct w u v)
    (trans (*-cong refl (+-cong rv (trans (-‿cong lu) (P.-‿distribʳ-* s x))))
    (trans (*-cong refl (sym (distribˡ s y (- x))))
    (trans (M.x∙yz≈y∙xz w s (y + (- x)))
      (trans (*-cong refl (proj₂ cancel)) (double-scale s b)))))

