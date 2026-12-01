{-# OPTIONS --safe --without-K #-}
-- Compute both child buffers once at a node. Their flat concatenation is
-- precisely the indexed transform of Radix2Product.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import NTT.Radix2Index
module NTT.Radix2Buffers (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (law : ∀ x → CommutativeRing._≈_ R (nf x) x)
  (tw rev : ∀ {k} → Path k → CommutativeRing.Carrier R) where

open CommutativeRing R using (Carrier)
import Data.Vec.Base as V
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
import NTT.Radix2Product R nf law tw rev as A
import NTT.Radix2Layers R nf 1 tw rev as L
import Polynomial.Negacyclic R nf law as P

forward : ∀ {k} h → Path k → A.Poly h → A.Poly h
forward zero p v = v
forward (suc h) p v = forward h (lo p) (V.zipWith (L.positive (tw p)) a b) V.++
                       forward h (hi p) (V.zipWith (L.negative (tw p)) a b)
  where a = V.take (width 1 h) v; b = V.drop (width 1 h) v

join : ∀ {h} → Carrier → A.Poly h → A.Poly h → A.Poly (suc h)
join w a b = V.zipWith (L.sum w) a b V.++ V.zipWith (L.difference w) a b

backward : ∀ {k} h → Path k → A.Poly h → A.Poly h
backward zero p v = v
backward (suc h) p v = join {h} (rev p)
  (backward h (lo p) (V.take (width 1 h) v)) (backward h (hi p) (V.drop (width 1 h) v))

forward-law : ∀ {k} h (a : L.State k h) p → forward h p (a p) ≡ L.pack h (L.forward h a) p
forward-law zero a p = refl
forward-law (suc h) a p = cong₂ V._++_ (forward-law h (L.split h a) (lo p))
                                       (forward-law h (L.split h a) (hi p))

backward-law : ∀ {k} h (a : L.State k h) p → backward h p (a p) ≡ L.backward h (L.unpack h a) p
backward-law zero a p = refl
backward-law (suc h) a p = cong₂ (join {h} (rev p)) (backward-law h (L.cut h a) (lo p))
                                                   (backward-law h (L.cut h a) (hi p))

inverse : ∀ h → Carrier → A.Poly h → A.Poly h
inverse h f v = P.scale f (backward h top v)

opaque
  unfolding A.ntt A.invNTT
  forward-exact : ∀ h v → forward h top v ≡ A.ntt h v
  forward-exact h v = forward-law h (A.input h v) top
  inverse-exact : ∀ h f v → inverse h f v ≡ A.invNTT h f v
  inverse-exact h f v = cong (P.scale f) (backward-law h (A.input h v) top)
