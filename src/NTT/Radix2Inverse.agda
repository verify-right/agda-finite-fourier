{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import NTT.Radix2Index
module NTT.Radix2Inverse (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-law : ∀ x → CommutativeRing._≈_ R (nf x) x)
  (b : ℕ) (tw rev : ∀ {k} → Path k → CommutativeRing.Carrier R) where

open CommutativeRing R
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤)
import Data.Vec.Base as V
import Data.Fin.Base as F
import Relation.Binary.PropositionalEquality as E
import NTT.Radix2Layers R nf b tw rev as L
import NTT.Radix2Local R nf nf-law as Local
open import NTT.VectorBlocks using (lookup-zip)

InverseSchedule : ℕ → ℕ → Set
InverseSchedule k zero = ⊤
InverseSchedule k (suc h) = (∀ (p : Path k) → rev p * tw p ≈ (- 1#)) × InverseSchedule (suc k) h

scale : ℕ → Carrier
scale zero = 1#
scale (suc h) = scale h + scale h

Scaled : ∀ {n} → Carrier → V.Vec Carrier n → V.Vec Carrier n → Set
Scaled s u a = ∀ i → V.lookup u i ≈ s * V.lookup a i

append-scaled : ∀ {m n} s (u a : V.Vec Carrier m) (v c : V.Vec Carrier n) →
  Scaled s u a → Scaled s v c → Scaled s (u V.++ v) (a V.++ c)
append-scaled s V.[] V.[] v c left right = right
append-scaled s (u V.∷ us) (a V.∷ as) v c left right F.zero = left F.zero
append-scaled s (u V.∷ us) (a V.∷ as) v c left right (F.suc i) =
  append-scaled s us as v c (λ j → left (F.suc j)) right i

recover-halves : ∀ {n} z w s (a c u v : V.Vec Carrier n) → w * z ≈ (- 1#) →
  Scaled s u (V.zipWith (L.positive z) a c) →
  Scaled s v (V.zipWith (L.negative z) a c) →
  Scaled (s + s)
    (V.zipWith (L.sum w) u v V.++ V.zipWith (L.difference w) u v) (a V.++ c)
recover-halves z w s a c u v inv left right = append-scaled (s + s)
  (V.zipWith (L.sum w) u v) a (V.zipWith (L.difference w) u v) c
  (λ i → E.subst (_≈ (s + s) * V.lookup a i) (E.sym (lookup-zip (L.sum w) u v i))
    (proj₁ (at-pair i)))
  (λ i → E.subst (_≈ (s + s) * V.lookup c i) (E.sym (lookup-zip (L.difference w) u v i))
    (proj₂ (at-pair i)))
  where
  at-pair = λ i → Local.scaled-pair z w s (V.lookup a i) (V.lookup c i)
    (V.lookup u i) (V.lookup v i) inv
    (E.subst (λ x → V.lookup u i ≈ s * x) (lookup-zip (L.positive z) a c i) (left i))
    (E.subst (λ x → V.lookup v i ≈ s * x) (lookup-zip (L.negative z) a c i) (right i))

-- The supplied frequency table may be any representative of the forward
-- result. This is the form needed to feed a pointwise product into the inverse.
recover : ∀ {k} h → InverseSchedule k h →
  (a : L.State k h) (t : L.State (end k h) 0) →
  (∀ p i → V.lookup (t p) i ≈ V.lookup (L.forward h a p) i) →
  ∀ p → Scaled (scale h) (L.backward h t p) (a p)
recover zero schedule a t eq p i = trans (eq p i) (sym (*-identityˡ _))
recover (suc h) (inv , rest) a t eq p =
  E.subst (Scaled (scale (suc h)) (L.merge h u p))
    (E.sym (proj₂ (proj₂ (V.splitAt (width b h) (a p)))))
    (recover-halves (tw p) (rev p) (scale h)
      (L.cut h a (lo p)) (L.cut h a (hi p)) (u (lo p)) (u (hi p))
      (inv p) (child (lo p)) (child (hi p)))
  where
  u = L.backward h t
  child = recover h rest (L.split h a) t eq


import Polynomial.Negacyclic R nf nf-law as P

scaled-recover : ∀ {k} h f → InverseSchedule k h → f * scale h ≈ 1# →
  (a : L.State k h) (t : L.State (end k h) 0) →
  (∀ p i → V.lookup (t p) i ≈ V.lookup (L.forward h a p) i) →
  ∀ p → P._≈ᵖ_ (P.scale f (L.backward h t p)) (a p)
scaled-recover h f inverse unit a t eq p i = trans (P.scale-at f (L.backward h t p) i)
  (trans (*-cong refl (recover h inverse a t eq p i))
    (trans (sym (*-assoc f (scale h) c)) (trans (*-cong unit refl) (*-identityˡ c))))
  where c = V.lookup (a p) i
