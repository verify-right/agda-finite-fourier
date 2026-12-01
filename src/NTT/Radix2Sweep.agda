{-# OPTIONS --safe --without-K #-}
-- Sequential, left-to-right block sweeps. The counter advances once per
-- block. A reverse sweep explicitly rejects an unmatched half-block.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_)
open import NTT.Radix2Index
module NTT.Radix2Sweep (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (b : ℕ) (entry : ℕ → CommutativeRing.Carrier R) where

open CommutativeRing R using (Carrier)
import Data.Vec.Base as V
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Maybe.Base as M using (Maybe; nothing; just)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
import Data.Nat.Properties as N
import Relation.Binary.PropositionalEquality as E
open E using (_≡_; refl; cong; cong₂; trans; sym; subst)
import NTT.Radix2Layers R nf b (λ p → entry (forwardIndex p)) (λ p → entry (reverseIndex p)) as L

Block : ℕ → Set
Block h = V.Vec Carrier (width b h)

lower upper : ∀ h → ℕ → Block (suc h) → Block h
lower h m v = V.zipWith (L.positive (entry m)) (V.take (width b h) v) (V.drop (width b h) v)
upper h m v = V.zipWith (L.negative (entry m)) (V.take (width b h) v) (V.drop (width b h) v)

join : ∀ h → ℕ → Block h → Block h → Block (suc h)
join h m l r = V.zipWith (L.sum (entry m)) l r V.++ V.zipWith (L.difference (entry m)) l r

forwardPass : ∀ h → ℕ → List (Block (suc h)) → List (Block h)
forwardPass h m [] = []
forwardPass h m (v ∷ vs) = lower h m v ∷ upper h m v ∷ forwardPass h (suc m) vs

reversePass : ∀ h → ℕ → List (Block h) → Maybe (List (Block (suc h)))
reversePass h m [] = just []
reversePass h m (v ∷ []) = nothing
reversePass h m (l ∷ r ∷ vs) = M.map (join h m l r ∷_) (reversePass h (m ∸ 1) vs)

-- The counter passed to a sweep is the first index actually read.
forwardRows : ∀ k h → List (Block h) → List (Block 0)
forwardRows k zero rows = rows
forwardRows k (suc h) rows = forwardRows (suc k) h (forwardPass h (width 1 k) rows)

reverseRows : ∀ k h → List (Block 0) → Maybe (List (Block h))
reverseRows k zero rows = just rows
reverseRows k (suc h) rows = reverseRows (suc k) h rows M.>>= reversePass h (width 1 (suc k) ∸ 1)

children : ∀ {k} → List (Path k) → List (Path (suc k))
children [] = []
children (p ∷ ps) = lo p ∷ hi p ∷ children ps

paths : ∀ k → List (Path k)
paths zero = top ∷ []
paths (suc k) = children (paths k)

Ordered : ∀ {k} → ℕ → List (Path k) → Set
Ordered i [] = ⊤
Ordered i (p ∷ ps) = (slot p ≡ i) × Ordered (suc i) ps

children-ordered : ∀ {k} i (ps : List (Path k)) → Ordered i ps → Ordered (i + i) (children ps)
children-ordered i [] ord = tt
children-ordered i (p ∷ ps) (eq , ord) =
  cong₂ _+_ eq eq , cong suc (cong₂ _+_ eq eq) ,
  subst (λ n → Ordered n (children ps)) (cong suc (N.+-suc i i)) (children-ordered (suc i) ps ord)

ordered : ∀ k → Ordered 0 (paths k)
ordered zero = refl , tt
ordered (suc k) = children-ordered 0 (paths k) (ordered k)

forward-pass : ∀ {k} h (a : L.State k (suc h)) i (ps : List (Path k)) → Ordered i ps →
  forwardPass h (width 1 k + i) (List.map a ps) ≡ List.map (L.split h a) (children ps)
forward-pass h a i [] _ = refl
forward-pass {k} h a i (p ∷ ps) (eq , ord) = cong₂ _∷_ (cong (λ m → lower h m (a p)) at-p)
  (cong₂ _∷_ (cong (λ m → upper h m (a p)) at-p)
    (trans (cong (λ m → forwardPass h m (List.map a ps)) (sym (N.+-suc (width 1 k) i)))
      (forward-pass h a (suc i) ps ord)))
  where at-p = cong (width 1 k +_) (sym eq)

previous : ∀ m i → (m ∸ i) ∸ 1 ≡ m ∸ suc i
previous m zero = refl
previous m (suc i) = trans (N.∸-+-assoc m (suc i) 1)
  (cong (m ∸_) (N.+-comm (suc i) 1))

reverse-pass : ∀ {k} h (a : L.State (suc k) h) i (ps : List (Path k)) → Ordered i ps →
  reversePass h ((width 1 (suc k) ∸ 1) ∸ i) (List.map a (children ps)) ≡ just (List.map (L.merge h a) ps)
reverse-pass h a i [] _ = refl
reverse-pass {k} h a i (p ∷ ps) (eq , ord) =
  trans (cong (M.map (join h (last ∸ i) (a (lo p)) (a (hi p)) ∷_))
    (trans (cong (λ m → reversePass h m (List.map a (children ps))) (previous last i))
      (reverse-pass h a (suc i) ps ord)))
    (cong (λ m → just (join h m (a (lo p)) (a (hi p)) ∷ List.map (L.merge h a) ps))
      (cong (last ∸_) (sym eq)))
  where last = width 1 (suc k) ∸ 1

rows : ∀ {k h} → L.State k h → List (Block h)
rows {k} a = List.map a (paths k)

forward-agrees : ∀ {k} h (a : L.State k h) →
  forwardRows k h (rows {h = h} a) ≡ rows {h = 0} (L.forward h a)
forward-agrees zero a = refl
forward-agrees {k} (suc h) a = trans (cong (forwardRows (suc k) h)
  (trans (cong (λ m → forwardPass h m (rows {h = suc h} a)) (sym (N.+-identityʳ (width 1 k))))
    (forward-pass h a 0 (paths k) (ordered k))))
  (forward-agrees h (L.split h a))

reverse-agrees : ∀ {k} h (a : L.State (end k h) 0) →
  reverseRows k h (rows {h = 0} a) ≡ just (rows {h = h} (L.backward h a))
reverse-agrees zero a = refl
reverse-agrees {k} (suc h) a rewrite reverse-agrees {suc k} h a =
  reverse-pass h (L.backward h a) 0 (paths k) (ordered k)

