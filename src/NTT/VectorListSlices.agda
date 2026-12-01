{-# OPTIONS --safe --without-K #-}
-- Relate chunk selection to ordinary list slices, without length transports.
module NTT.VectorListSlices where
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
import Data.List.Base as L
import Data.List.Properties as LP
import Data.Fin.Base as Fin
import Data.Vec.Base as V
import NTT.VectorBlocks as Blocks
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

toList-take : ∀ {A : Set} (m : ℕ) {n} (xs : V.Vec A (m + n)) →
  V.toList (V.take m xs) ≡ L.take m (V.toList xs)
toList-take zero xs = refl
toList-take (suc m) (x V.∷ xs) = cong (x ∷_) (toList-take m xs)

toList-drop : ∀ {A : Set} (m : ℕ) {n} (xs : V.Vec A (m + n)) →
  V.toList (V.drop m xs) ≡ L.drop m (V.toList xs)
toList-drop zero xs = refl
toList-drop (suc m) (x V.∷ xs) = toList-drop m xs

take-full-list : ∀ {A : Set} (m : ℕ) (xs : V.Vec A (m + zero)) →
  V.toList (V.take m xs) ≡ V.toList xs
take-full-list zero V.[] = refl
take-full-list (suc m) (x V.∷ xs) = cong (x ∷_) (take-full-list m xs)

chunk-list : ∀ {A : Set} (count width : ℕ) (xs : V.Vec A (count * width)) (i : Fin.Fin count) →
  V.toList (V.lookup (Blocks.chunks count width xs) i) ≡
    L.take width (L.drop (Fin.toℕ i * width) (V.toList xs))
chunk-list zero width V.[] ()
chunk-list (suc count) width xs Fin.zero = toList-take width xs
chunk-list (suc count) width xs (Fin.suc i) =
  trans (chunk-list count width (V.drop width xs) i)
  (trans (cong (λ ys → L.take width (L.drop (Fin.toℕ i * width) ys)) (toList-drop width xs))
    (cong (L.take width) (LP.drop-drop width (Fin.toℕ i * width) (V.toList xs))))

take-prefix : ∀ {A : Set} (n m : ℕ) (xs : List A) → L.take n (L.take (n + m) xs) ≡ L.take n xs
take-prefix zero m xs = refl
take-prefix (suc n) m [] = refl
take-prefix (suc n) m (x ∷ xs) = cong (x ∷_) (take-prefix n m xs)

half : ∀ {A : Set} {n} → ℕ → V.Vec A (n + n) → V.Vec A n
half zero xs = V.take _ xs
half (suc _) xs = V.drop _ xs
branch-offset : ℕ → ℕ → ℕ
branch-offset zero width = zero
branch-offset (suc _) width = width

selected-chunk-list : ∀ {A : Set} (count width : ℕ)
  (xs : V.Vec A (count * (width + width))) (i : Fin.Fin count) (bit : ℕ) →
  V.toList (half {n = width} bit (V.lookup (Blocks.chunks count (width + width) xs) i)) ≡
    L.take width (L.drop (Fin.toℕ i * (width + width) + branch-offset bit width) (V.toList xs))
selected-chunk-list count width xs i zero =
  trans (toList-take width (V.lookup (Blocks.chunks count (width + width) xs) i))
  (trans (cong (L.take width) (chunk-list count (width + width) xs i))
  (trans (take-prefix width width (L.drop (Fin.toℕ i * (width + width)) (V.toList xs)))
    (cong (λ k → L.take width (L.drop k (V.toList xs))) (sym (NP.+-identityʳ (Fin.toℕ i * (width + width)))))))
selected-chunk-list count width xs i (suc bit) =
  trans (toList-drop width (V.lookup (Blocks.chunks count (width + width) xs) i))
  (trans (cong (L.drop width) (chunk-list count (width + width) xs i))
  (trans (sym (LP.take-drop width width (L.drop (Fin.toℕ i * (width + width)) (V.toList xs))))
    (cong (L.take width) (LP.drop-drop (Fin.toℕ i * (width + width)) width (V.toList xs)))))
