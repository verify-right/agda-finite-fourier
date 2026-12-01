{-# OPTIONS --safe --cubical-compatible -WnoUnsupportedIndexedMatch #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Repair.Prediction (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_; map)
import Data.Fin.Base as F
import Relation.Binary.PropositionalEquality as E
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as A
import Algebra.Properties.Monoid.Mult *-monoid as Power
import Polynomial.Vector semiring as V

Stream = ℕ → Carrier
infix 4 _∼_
_∼_ : Stream → Stream → Set
f ∼ g = ∀ i → f i ≈ g i

one : Stream
one zero = 1#
one (suc k) = 0#

-- Multiply a formal coefficient stream by 1+T, or divide by the same series (its constant term is one).
up down : Stream → Stream
up f zero = f 0
up f (suc j) = f (suc j) + f j
down f zero = f 0
down f (suc j) = f (suc j) - down f j

up-down : ∀ f → up (down f) ∼ f
up-down f zero = refl
up-down f (suc j) = trans (+-assoc _ _ _) (trans (+-cong refl (-‿inverseˡ _)) (+-identityʳ _))

up-cong : ∀ {f g} → f ∼ g → up f ∼ up g
up-cong eq zero = eq zero
up-cong eq (suc j) = +-cong (eq (suc j)) (eq j)

iter : ℕ → (Stream → Stream) → Stream → Stream
iter zero op f = f
iter (suc k) op f = op (iter k op f)

shift-start : ℤ → Stream
shift-start (+ n) = iter n down one
shift-start -[1+ n ] = iter (suc n) up one

advance-cong : ∀ n {f g} → f ∼ g → iter n up f ∼ iter n up g
advance-cong zero eq = eq
advance-cong (suc n) eq = up-cong (advance-cong n eq)

commute : ∀ n f → iter n up (up f) ∼ up (iter n up f)
commute zero f j = refl
commute (suc n) f = up-cong (commute n f)

cancel : ∀ n f → iter n up (iter n down f) ∼ f
cancel zero f j = refl
cancel (suc n) f j = trans (sym (commute n (down (iter n down f)) j))
  (trans (advance-cong n (up-down (iter n down f)) j) (cancel n f j))

compose : ∀ n m f → iter (n N.+ m) up f ∼ iter n up (iter m up f)
compose zero m f j = refl
compose (suc n) m f = up-cong (compose n m f)

-- Difference c-u is k. Both signs of the lower endpoint are allowed.
Offset : ℤ → ℕ → ℕ → Set
Offset (+ n) c k = c E.≡ k N.+ n
Offset -[1+ n ] c k = k E.≡ c N.+ suc n

translate : ∀ u c k → Offset u c k → iter c up (shift-start u) ∼ iter k up one
translate (+ n) .(k N.+ n) k E.refl j = trans (compose k n (shift-start (+ n)) j) (advance-cong k (cancel n one) j)
translate -[1+ n ] c .(c N.+ suc n) E.refl j = sym (compose c (suc n) one j)

-- The first d + 1 coefficients of a stream, lowest degree first.
prefix : ∀ d → Stream → Vec Carrier (suc d)
prefix zero f = f 0 ∷ []
prefix (suc d) f = f 0 ∷ prefix d (λ j → f (suc j))

-- Horner evaluation of the first d + 1 coefficients.
horner : ℕ → Carrier → Stream → Carrier
horner d t f = V.eval (prefix d f) t

prefix-cong : ∀ d {f g} → f ∼ g → prefix d f V.≈ᵖ prefix d g
prefix-cong zero eq F.zero = eq 0
prefix-cong (suc d) eq F.zero = eq 0
prefix-cong (suc d) eq (F.suc i) = prefix-cong d (λ j → eq (suc j)) i

horner-cong : ∀ d t {f g} → f ∼ g → horner d t f ≈ horner d t g
horner-cong d t {f} {g} eq = V.eval-cong (prefix d f) (prefix d g) (prefix-cong d eq) t

private
  constant : ∀ a t → a + t * 0# ≈ a
  constant a t = trans (+-cong refl (zeroʳ t)) (+-identityʳ a)

  add-values : ∀ d t f g → horner d t (λ i → f i + g i) ≈ horner d t f + horner d t g
  add-values zero t f g = trans (constant _ t) (sym (+-cong (constant (f 0) t) (constant (g 0) t)))
  add-values (suc d) t f g = trans (+-cong refl (*-cong refl (add-values d t (λ i → f (suc i)) (λ i → g (suc i)))))
    (trans (+-cong refl (distribˡ t _ _)) (A.medial _ _ _ _))

pascal : ∀ d t f → horner (suc d) t (up f) ≈ horner (suc d) t f + t * horner d t f
pascal d t f = trans (+-cong refl (*-cong refl (add-values d t (λ i → f (suc i)) f)))
  (trans (+-cong refl (distribˡ t _ _)) (sym (+-assoc _ _ _)))

private
  high : ∀ k j → k N.< j → iter k up one j ≈ 0#
  high zero (suc j) h = refl
  high (suc k) (suc j) (s≤s h) = trans (+-cong (high k (suc j) (NP.m≤n⇒m≤1+n h)) (high k j h)) (+-identityˡ _)

  trim : ∀ d t f → f (suc d) ≈ 0# → horner (suc d) t f ≈ horner d t f
  trim zero t f vanish = +-cong refl (*-cong refl (trans (constant (f 1) t) vanish))
  trim (suc d) t f vanish = +-cong refl (*-cong refl (trim d t (λ i → f (suc i)) vanish))

binomial : ∀ k d t → k ≤ d → horner d t (iter k up one) ≈ k Power.× (1# + t)
binomial zero zero t h = constant 1# t
binomial zero (suc d) t h = trans (trim d t one refl) (binomial zero d t z≤n)
binomial (suc k) (suc d) t (s≤s le) = trans (pascal d t (iter k up one))
  (trans (+-cong (trans (trim d t (iter k up one) (high k (suc d) (s≤s le))) ih) (*-cong refl ih))
    (trans (+-cong (sym (*-identityˡ _)) refl) (sym (distribʳ _ 1# t))))
  where ih = binomial k d t le

-- A read-once-per-monomial polynomial. The second index bounds total
-- degree in the input variables, independently of characteristic.
data Form : ℕ → ℕ → Set where
  con : ∀ {d} → Carrier → Form 0 d
  skip : ∀ {m d} → Form m d → Form (suc m) d
  affine : ∀ {m d} → Form m (suc d) → Carrier → Form m d → Form (suc m) (suc d)

eval : ∀ {m d} → Form m d → Vec Carrier m → Carrier
eval (con a) [] = a
eval (skip p) (_ ∷ xs) = eval p xs
eval (affine p t q) (x ∷ xs) = eval p xs + x * (t * eval q xs)

polynomial : ∀ m d → Carrier → Stream → Form m d
polynomial zero d t f = con (horner d t f)
polynomial (suc m) zero t f = skip (polynomial m 0 t f)
polynomial (suc m) (suc d) t f = affine (polynomial m (suc d) t f) t (polynomial m d t f)

bit : Bool → Carrier
bit false = 0#
bit true = 1#

count : ∀ {m} → Vec Bool m → ℕ
count [] = 0
count (false ∷ bs) = count bs
count (true ∷ bs) = suc (count bs)

evaluate : ∀ {m} (bs : Vec Bool m) d t f →
  eval (polynomial m d t f) (map bit bs) ≈ horner d t (iter (count bs) up f)
evaluate [] d t f = refl
evaluate (false ∷ bs) zero t f = evaluate bs zero t f
evaluate (true ∷ bs) zero t f = evaluate bs zero t f
evaluate (false ∷ bs) (suc d) t f = trans (+-cong (evaluate bs (suc d) t f) (zeroˡ _)) (+-identityʳ _)
evaluate (true ∷ bs) (suc d) t f = trans (+-cong (evaluate bs (suc d) t f)
  (trans (*-identityˡ _) (*-cong refl (evaluate bs d t f)))) (sym (pascal d t (iter (count bs) up f)))

predict-window : ∀ {m} (bs : Vec Bool m) u d k t → Offset u (count bs) k → k ≤ d →
  eval (polynomial m d t (shift-start u)) (map bit bs) ≈ k Power.× (1# + t)
predict-window bs u d k t pos le = trans (evaluate bs d t (shift-start u))
  (trans (horner-cong d t (translate u (count bs) k pos)) (binomial k d t le))
