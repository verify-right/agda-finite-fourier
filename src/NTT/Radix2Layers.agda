{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import NTT.Radix2Index
module NTT.Radix2Layers (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (b : ℕ) (tw rev : ∀ {k} → Path k → CommutativeRing.Carrier R) where

open CommutativeRing R
import Data.Vec.Base as V
open Layout Carrier b public using (State; cut; pack; unpack; unpack-of-blocks; pack-unpack)

-- Forward and reverse COUNTERS are separate. Inverse uses the negative of
-- the reverse table entry, precisely as in FIPS 204 Algorithm 42.
positive negative : Carrier → Carrier → Carrier → Carrier
positive z a c = nf (a + nf (z * c))
negative z a c = nf (a + (- nf (z * c)))
sum difference : Carrier → Carrier → Carrier → Carrier
sum z u v = nf (u + v)
difference z u v = nf ((- z) * nf (u + (- v)))

split : ∀ {k} h → State k (suc h) → State (suc k) h
split h a (lo p) = V.zipWith (positive (tw p)) (cut h a (lo p)) (cut h a (hi p))
split h a (hi p) = V.zipWith (negative (tw p)) (cut h a (lo p)) (cut h a (hi p))

merge : ∀ {k} h → State (suc k) h → State k (suc h)
merge h t p = V.zipWith (sum (rev p)) (t (lo p)) (t (hi p)) V.++
              V.zipWith (difference (rev p)) (t (lo p)) (t (hi p))

forward : ∀ {k} h → State k h → State (end k h) 0
forward zero a = a
forward (suc h) a = forward h (split h a)

backward : ∀ {k} h → State (end k h) 0 → State k h
backward zero t = t
backward (suc h) t = merge h (backward h t)

-- The factor for a block is X^(block length) - factorValue p.
factorValue : ∀ {k} → Path k → Carrier
factorValue top = - 1#
factorValue (lo p) = tw p
factorValue (hi p) = - tw p

