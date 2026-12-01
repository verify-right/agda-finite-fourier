{-# OPTIONS --safe --without-K #-}
-- A stage has one block for each binary prefix. Extending the prefix
-- chooses the first or second contiguous half of that block.
module NTT.Radix2Index where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Data.Product.Base using (proj₂)
import Data.Vec.Base as V
import NTT.VectorBlocks as B

data Path : ℕ → Set where
  top : Path 0
  lo hi : ∀ {k} → Path k → Path (suc k)

width : ℕ → ℕ → ℕ
width b zero = b
width b (suc h) = width b h + width b h

slot : ∀ {k} → Path k → ℕ
slot top = 0
slot (lo p) = slot p + slot p
slot (hi p) = suc (slot p + slot p)

-- At depth k the forward counter starts at 2^k, and the inverse
-- counter starts at 2^(k+1)-1. Both visit blocks in increasing slot order.
forwardIndex reverseIndex : ∀ {k} → Path k → ℕ
forwardIndex {k} p = width 1 k + slot p
reverseIndex {k} p = (width 1 (suc k) ∸ 1) ∸ slot p

end : ℕ → ℕ → ℕ
end k zero = k
end k (suc h) = end (suc k) h

module Layout (A : Set) (b : ℕ) where
  State : ℕ → ℕ → Set
  State k h = Path k → V.Vec A (width b h)

  cut : ∀ {k} h → State k (suc h) → State (suc k) h
  cut h a (lo p) = V.take (width b h) (a p)
  cut h a (hi p) = V.drop (width b h) (a p)

  pack : ∀ {k} h → State (end k h) 0 → State k h
  pack zero table p = table p
  pack (suc h) table p = pack h table (lo p) V.++ pack h table (hi p)

  unpack : ∀ {k} h → State k h → State (end k h) 0
  unpack zero a = a
  unpack (suc h) a = unpack h (cut h a)

  unpack-of-blocks : ∀ {k} h (table : State (end k h) 0) (a : State k h) →
    (∀ p → a p ≡ pack h table p) → ∀ u → unpack h a u ≡ table u
  unpack-of-blocks zero table a eq = eq
  unpack-of-blocks (suc h) table a eq =
    unpack-of-blocks h table (cut h a) cut-eq
    where
    cut-eq : ∀ p → cut h a p ≡ pack h table p
    cut-eq (lo p) = E.trans (E.cong (V.take (width b h)) (eq p))
      (B.take-append (pack h table (lo p)) (pack h table (hi p)))
    cut-eq (hi p) = E.trans (E.cong (V.drop (width b h)) (eq p))
      (B.drop-append (pack h table (lo p)) (pack h table (hi p)))

  pack-unpack : ∀ {k} h (a : State k h) p → pack h (unpack h a) p ≡ a p
  pack-unpack zero a p = E.refl
  pack-unpack (suc h) a p = E.trans
    (E.cong₂ V._++_ (pack-unpack h (cut h a) (lo p)) (pack-unpack h (cut h a) (hi p)))
    (E.sym (proj₂ (proj₂ (V.splitAt (width b h) (a p)))))


  zip-append : ∀ {m n} (f : A → A → A) (a c : V.Vec A m) (u v : V.Vec A n) →
    V.zipWith f a c V.++ V.zipWith f u v ≡ V.zipWith f (a V.++ u) (c V.++ v)
  zip-append f V.[] V.[] u v = E.refl
  zip-append f (a V.∷ as) (c V.∷ cs) u v = E.cong (f a c V.∷_) (zip-append f as cs u v)

  pack-zip : ∀ {k} h (f : A → A → A) (a c : State (end k h) 0) (p : Path k) →
    pack h (λ u → V.zipWith f (a u) (c u)) p ≡ V.zipWith f (pack h a p) (pack h c p)
  pack-zip zero f a c p = E.refl
  pack-zip (suc h) f a c p = E.trans
    (E.cong₂ V._++_ (pack-zip h f a c (lo p)) (pack-zip h f a c (hi p)))
    (zip-append f (pack h a (lo p)) (pack h c (lo p)) (pack h a (hi p)) (pack h c (hi p)))
