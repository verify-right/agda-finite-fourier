{-# OPTIONS --safe --without-K #-}
module NTT.VectorBlocks where
import Data.Vec.Properties
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_; _+_)
open import Data.Product using (proj₁; proj₂)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

take-append : ∀ {A : Set} {m n} (xs : V.Vec A m) (ys : V.Vec A n) → V.take m (xs V.++ ys) ≡ xs
take-append V.[] ys = refl
take-append (x V.∷ xs) ys rewrite take-append xs ys = refl

drop-append : ∀ {A : Set} {m n} (xs : V.Vec A m) (ys : V.Vec A n) → V.drop m (xs V.++ ys) ≡ ys
drop-append V.[] ys = refl
drop-append (x V.∷ xs) ys = drop-append xs ys

map-append : ∀ {A B : Set} {m n} (f : A → B) (xs : V.Vec A m) (ys : V.Vec A n) →
  V.map f (xs V.++ ys) ≡ V.map f xs V.++ V.map f ys
map-append f V.[] ys = refl
map-append f (x V.∷ xs) ys = cong (f x V.∷_) (map-append f xs ys)

concat-injective : ∀ {A : Set} {n k} (xs ys : V.Vec (V.Vec A k) n) →
  V.concat xs ≡ V.concat ys → xs ≡ ys
concat-injective V.[] V.[] h = refl
concat-injective {k = k} (x V.∷ xs) (y V.∷ ys) h =
  cong₂ V._∷_
    (trans (sym (take-append x (V.concat xs)))
      (trans (cong (V.take k) h) (take-append y (V.concat ys))))
    (concat-injective xs ys
      (trans (sym (drop-append x (V.concat xs)))
        (trans (cong (V.drop k) h) (drop-append y (V.concat ys)))))

group-concat : ∀ {A : Set} {n k} (xs : V.Vec (V.Vec A k) n) →
  proj₁ (V.group n k (V.concat xs)) ≡ xs
group-concat {n = n} {k} xs = sym (concat-injective xs
  (proj₁ (V.group n k (V.concat xs))) (proj₂ (V.group n k (V.concat xs))))

-- Proof-free grouping has the same executable action as Vec.group, but its
-- recursive form also supports structural relational reasoning.
chunks : ∀ {A : Set} (n k : Nat) → V.Vec A (n * k) → V.Vec (V.Vec A k) n
chunks zero k V.[] = V.[]
chunks (suc n) k xs = V.take k xs V.∷ chunks n k (V.drop k xs)

concat-chunks : ∀ {A : Set} (n k : Nat) (xs : V.Vec A (n * k)) → V.concat (chunks n k xs) ≡ xs
concat-chunks zero k V.[] = refl
concat-chunks (suc n) k xs =
  trans (cong (V.take k xs V.++_) (concat-chunks n k (V.drop k xs)))
    (sym (proj₂ (proj₂ (V.splitAt k xs))))

chunks-concat : ∀ {A : Set} {n k} (xs : V.Vec (V.Vec A k) n) → chunks n k (V.concat xs) ≡ xs
chunks-concat {n = n} {k} xs = sym (concat-injective xs (chunks n k (V.concat xs))
  (sym (concat-chunks n k (V.concat xs))))

take-map : ∀ {A B : Set} (m : Nat) {n} (f : A → B) (xs : V.Vec A (m + n)) →
  V.take m (V.map f xs) ≡ V.map f (V.take m xs)
take-map zero f xs = refl
take-map (suc m) f (x V.∷ xs) rewrite take-map m f xs = refl

drop-map : ∀ {A B : Set} (m : Nat) {n} (f : A → B) (xs : V.Vec A (m + n)) →
  V.drop m (V.map f xs) ≡ V.map f (V.drop m xs)
drop-map zero f xs = refl
drop-map (suc m) f (x V.∷ xs) = drop-map m f xs

map-zip : ∀ {A B C D : Set} {n} (f : C → D) (g : A → B → C) (xs : V.Vec A n) (ys : V.Vec B n) →
  V.map f (V.zipWith g xs ys) ≡ V.zipWith (λ x y → f (g x y)) xs ys
map-zip f g V.[] V.[] = refl
map-zip f g (x V.∷ xs) (y V.∷ ys) = cong (f (g x y) V.∷_) (map-zip f g xs ys)

map-concat : ∀ {A B : Set} {n k} (f : A → B) (xss : V.Vec (V.Vec A k) n) →
  V.map f (V.concat xss) ≡ V.concat (V.map (V.map f) xss)
map-concat f V.[] = refl
map-concat f (xs V.∷ xss) rewrite map-append f xs (V.concat xss) | map-concat f xss = refl

chunks-map : ∀ {A B : Set} (n k : Nat) (f : A → B) (xs : V.Vec A (n * k)) →
  chunks n k (V.map f xs) ≡ V.map (V.map f) (chunks n k xs)
chunks-map zero k f V.[] = refl
chunks-map (suc n) k f xs
  rewrite take-map k f xs | drop-map k f xs | chunks-map n k f (V.drop k xs) = refl

zip-map : ∀ {A B C D E : Set} {n} (f : C → D → E) (g : A → C) (h : B → D)
  (xs : V.Vec A n) (ys : V.Vec B n) →
  V.zipWith f (V.map g xs) (V.map h ys) ≡ V.zipWith (λ x y → f (g x) (h y)) xs ys
zip-map f g h V.[] V.[] = refl
zip-map f g h (x V.∷ xs) (y V.∷ ys) = cong (f (g x) (h y) V.∷_) (zip-map f g h xs ys)

-- Data.Vec.Properties.lookup-zipWith with the index last.
lookup-zip : ∀ {A B C : Set} {n} (f : A → B → C) (xs : V.Vec A n) (ys : V.Vec B n) i →
  V.lookup (V.zipWith f xs ys) i ≡ f (V.lookup xs i) (V.lookup ys i)
lookup-zip f xs ys i = Data.Vec.Properties.lookup-zipWith f i xs ys
