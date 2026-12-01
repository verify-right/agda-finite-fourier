{-# OPTIONS --safe --without-K #-}
-- Relate contiguous halves in a dense array to the block number used by
-- the FIPS counter. The lookup and offset proofs hold for every height.
module NTT.Radix2Address where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as N
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
import Data.Vec.Base as V
import Relation.Binary.PropositionalEquality as E
open E using (_≡_; refl; cong; trans; sym)
open import NTT.Radix2Index

pathAt : ∀ {k} h → Path k → F.Fin (width 1 h) → Path (end k h)
pathAt zero p i = p
pathAt (suc h) p i with F.splitAt (width 1 h) i
... | inj₁ j = pathAt h (lo p) j
... | inj₂ j = pathAt h (hi p) j

left-offset : ∀ n a → (a + a) * n ≡ a * (n + n)
left-offset n a = trans (N.*-distribʳ-+ n a a) (sym (N.*-distribˡ-+ a n n))

offset : ∀ {k} h (p : Path k) i → slot (pathAt h p i) ≡ slot p * width 1 h + F.toℕ i
offset zero p F.zero = sym (trans (N.+-identityʳ (slot p * 1)) (N.*-identityʳ (slot p)))
offset (suc h) p i with F.splitAt (width 1 h) i in eq
... | inj₁ j = trans (offset h (lo p) j)
  (E.cong₂ _+_ (left-offset n (slot p))
    (trans (sym (FP.toℕ-↑ˡ j n)) (cong F.toℕ (FP.splitAt⁻¹-↑ˡ {i = i} eq))))
  where n = width 1 h
... | inj₂ j = trans (offset h (hi p) j)
  (trans (cong (_+ F.toℕ j) (trans (cong (n +_) (left-offset n (slot p))) (N.+-comm n base)))
    (trans (N.+-assoc base n (F.toℕ j))
      (cong (base +_) (trans (sym (FP.toℕ-↑ʳ n j)) (cong F.toℕ (FP.splitAt⁻¹-↑ʳ {i = i} eq))))))
  where
  n = width 1 h
  base = slot p * (n + n)

left-at : ∀ {A : Set} {m n} (a : V.Vec A m) (b : V.Vec A n) i →
  V.lookup (a V.++ b) (i F.↑ˡ n) ≡ V.lookup a i
left-at (a V.∷ as) b F.zero = refl
left-at (a V.∷ as) b (F.suc i) = left-at as b i

right-at : ∀ {A : Set} {m n} (a : V.Vec A m) (b : V.Vec A n) i →
  V.lookup (a V.++ b) (m F.↑ʳ i) ≡ V.lookup b i
right-at V.[] b i = refl
right-at (a V.∷ as) b i = right-at as b i

pack-at : ∀ {A k} h (t : Layout.State A 1 (end k h) 0) (p : Path k) i →
  V.lookup (Layout.pack A 1 h t p) i ≡ V.lookup (t (pathAt h p i)) F.zero
pack-at zero t p F.zero = refl
pack-at (suc h) t p i with F.splitAt (width 1 h) i in eq
... | inj₁ j = trans (cong (V.lookup (l V.++ r)) (sym (FP.splitAt⁻¹-↑ˡ {i = i} eq)))
  (trans (left-at l r j) (pack-at h t (lo p) j))
  where
  l = Layout.pack _ 1 h t (lo p)
  r = Layout.pack _ 1 h t (hi p)
... | inj₂ j = trans (cong (V.lookup (l V.++ r)) (sym (FP.splitAt⁻¹-↑ʳ {i = i} eq)))
  (trans (right-at l r j) (pack-at h t (hi p) j))
  where
  l = Layout.pack _ 1 h t (lo p)
  r = Layout.pack _ 1 h t (hi p)


open import Data.Nat.Base using (_≤_; _<_; _∸_)
open import Data.Product.Base using (_×_; _,_)

-- Every actual read is in the appropriate table window. In particular the
-- eight FIPS 204 layers only read slots 1 through 255 of Appendix B.
private
  two-slots : ∀ {a w} → a < w → suc (a + a) < w + w
  two-slots {a} {w} less = E.subst (_≤ w + w) (cong suc (N.+-suc a a))
    (N.+-mono-≤ less less)

slot-bound : ∀ {k} (p : Path k) → slot p < width 1 k
slot-bound top = N.≤-refl
slot-bound (lo p) = N.<-trans (N.n<1+n _) (two-slots (slot-bound p))
slot-bound (hi p) = two-slots (slot-bound p)

private
  reverse-window : ∀ w i → i < w →
    (w ≤ ((w + w ∸ 1) ∸ i)) × (((w + w ∸ 1) ∸ i) < w + w)
  reverse-window zero i ()
  reverse-window (suc w) i less = E.subst (_≤ (w + suc w) ∸ i)
    (N.m+n∸m≡n w (suc w))
    (N.∸-monoʳ-≤ (w + suc w) (N.suc[m]≤n⇒m≤pred[n] less)) ,
    N.≤-<-trans (N.m∸n≤m (w + suc w) i) (N.n<1+n _)

table-window : ∀ {k} (p : Path k) →
  ((width 1 k ≤ forwardIndex p) × (forwardIndex p < width 1 (suc k))) ×
  ((width 1 k ≤ reverseIndex p) × (reverseIndex p < width 1 (suc k)))
table-window {k} p = (N.m≤m+n w (slot p) , N.+-monoʳ-< w (slot-bound p)) ,
  reverse-window w (slot p) (slot-bound p)
  where w = width 1 k
