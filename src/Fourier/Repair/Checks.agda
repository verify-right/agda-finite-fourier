{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/Checks.agda.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Repair.Checks (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; padRight)
open import Algebra.FiniteSums R using (sum; sum-cong; sum-zero; sum-add; sum-mulˡ)
open import Fourier.Vandermonde R
import Polynomial.Newton R as N
open import Algebra.FinitePowerOrder *-monoid using (_^_)
open import Fourier.Hermite R using (restore; remove)
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as A
import Algebra.Properties.AbelianGroup +-abelianGroup as G
import Algebra.Properties.Ring ring as Ring
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Relation.Binary.PropositionalEquality as E

-- A selection is an increasing embedding with executable restriction.
data Selection : ℕ → ℕ → Set where
  end : Selection 0 0
  skip : ∀ {j w} → Selection j w → Selection j (suc w)
  take : ∀ {j w} → Selection j w → Selection (suc j) (suc w)

embed : ∀ {j w} → Selection j w → Fin j → Fin w
embed (skip q) i = F.suc (embed q i)
embed (take q) F.zero = F.zero
embed (take q) (F.suc i) = F.suc (embed q i)

selected : ∀ {j w} → Selection j w → Vec Carrier w → Vec Carrier j
selected end [] = []
selected (skip q) (x ∷ xs) = selected q xs
selected (take q) (x ∷ xs) = x ∷ selected q xs

at-selected : ∀ {j w} (q : Selection j w) (xs : Vec Carrier w) i →
  lookup (selected q xs) i E.≡ lookup xs (embed q i)
at-selected (skip q) (x ∷ xs) i = at-selected q xs i
at-selected (take q) (x ∷ xs) F.zero = E.refl
at-selected (take q) (x ∷ xs) (F.suc i) = at-selected q xs i

-- Only skipped rows have a proof obligation. Selected rows may be correct too.
Off : ∀ {j w} → Selection j w → (Fin w → Set) → Set
Off end P = Data.Unit.Base.⊤
  where import Data.Unit.Base
Off (skip q) P = P F.zero × Off q (λ i → P (F.suc i))
Off (take q) P = Off q (λ i → P (F.suc i))

classify : ∀ {j w} (q : Selection j w) (P : Fin w → Set) → Off q P → ∀ i →
  Data.Product.Base.Σ (Fin j) (λ k → embed q k E.≡ i) ⊎ P i
classify (skip q) P (h , hs) F.zero = inj₂ h
classify (skip q) P (h , hs) (F.suc i) with classify q (λ j → P (F.suc j)) hs i
... | inj₁ (k , eq) = inj₁ (k , E.cong F.suc eq)
... | inj₂ v = inj₂ v
classify (take q) P hs F.zero = inj₁ (F.zero , E.refl)
classify (take q) P hs (F.suc i) with classify q (λ j → P (F.suc j)) hs i
... | inj₁ (k , eq) = inj₁ (F.suc k , E.cong F.suc eq)
... | inj₂ v = inj₂ v

sparse : ∀ {j w} (q : Selection j w) (xs : Vec Carrier w) (p : Fin w → Carrier) z (x : Fin w → Carrier) (h : ℕ) →
  Off q (λ i → p i ≈ z) →
  check xs (λ i → (p i - z) * x i) h ≈ check (selected q xs) (λ i → (p (embed q i) - z) * x (embed q i)) h
sparse end [] p z x h off = refl
sparse (skip q) (a ∷ xs) p z x h (eq , off) = trans (+-cong
  (trans (*-cong refl (trans (*-cong (trans (+-cong eq refl) (-‿inverseʳ z)) refl) (zeroˡ _))) (zeroʳ _))
  (sparse q xs (λ i → p (F.suc i)) z (λ i → x (F.suc i)) h off)) (+-identityˡ _)
sparse (take q) (a ∷ xs) p z x h off = +-cong refl (sparse q xs (λ i → p (F.suc i)) z (λ i → x (F.suc i)) h off)

-- Coefficient h of H(PX)-z HX, before restricting to the exceptional rows.
check-difference : ∀ {w} (xs : Vec Carrier w) p z x h →
  check xs (λ i → p i * x i) h - z * check xs x h ≈ check xs (λ i → (p i - z) * x i) h
check-difference [] p z x h = trans (+-cong refl (-‿cong (zeroʳ z))) (-‿inverseʳ 0#)
check-difference (a ∷ xs) p z x h = trans (+-cong refl
  (trans (-‿cong (distribˡ z _ _)) (sym (G.⁻¹-∙-comm _ _))))
  (trans (A.medial _ _ _ _) (+-cong row (check-difference xs (λ i → p (F.suc i)) z (λ i → x (F.suc i)) h)))
  where
  b = a ^ h
  v = x F.zero
  row = trans (+-cong refl (trans (-‿cong (M.x∙yz≈y∙xz z b v)) (Ring.-‿distribʳ-* b (z * v))))
    (trans (sym (distribˡ b _ _)) (*-cong refl (trans (+-cong refl (Ring.-‿distribˡ-* z v)) (sym (distribʳ v _ _)))))

-- Embed polynomial coefficients in the fixed-width return table.
lift : ∀ {s w} → Vec Carrier w → Vec Carrier s → Fin w → Carrier
lift xs a i = N.eval a (lookup xs i)

pad-eval : ∀ {j s} (le : j ≤ s) (v : Vec Carrier j) t →
  N.eval (padRight le 0# v) t ≈ N.eval v t
pad-eval {s = s} le [] t = zeros s
  where
  zeros : ∀ n → N.eval (V.replicate n 0#) t ≈ 0#
  zeros zero = refl
  zeros (suc n) = trans (+-cong refl (trans (*-cong refl (zeros n)) (zeroʳ t))) (+-identityˡ _)
pad-eval (s≤s le) (a ∷ v) t = +-cong refl (*-cong refl (pad-eval le v t))

narrow : ∀ {j s} → .(j ≤ s) → Fin j → Fin s
narrow = λ le i → F.inject≤ i le

module Table {w j s} (xs : Vec Carrier w) (q : Selection j w) (fits : j ≤ s)
             (units : N.Units (selected q xs)) where
  sites = selected q xs

  coefficients : (Fin j → Carrier) → Vec Carrier s
  coefficients v = padRight fits 0# (N.interpolate sites units v)

  lift-at : ∀ v k → lift xs (coefficients v) (embed q k) ≈ v k
  lift-at v k = E.subst (λ b → N.eval (coefficients v) b ≈ v k) (at-selected q xs k)
    (trans (pad-eval fits (N.interpolate sites units v) _) (N.at-nodes sites units v k))

  amplitudes : Carrier → (Fin s → Carrier) → (Fin s → Carrier) → Fin j → Carrier
  amplitudes z hp hx = recover sites units (λ k → hp (narrow fits k) - z * hx (narrow fits k))

  amplitudes-correct : ∀ p z x hp hx → Off q (λ i → p i ≈ z) →
    (∀ k → hp k ≈ check xs (λ i → p i * x i) (F.toℕ k)) →
    (∀ k → hx k ≈ check xs x (F.toℕ k)) →
    ∀ k → amplitudes z hp hx k ≈ (p (embed q k) - z) * x (embed q k)
  amplitudes-correct p z x hp hx off hp-ok hx-ok = recover-correct sites units (λ i → (p (embed q i) - z) * x (embed q i)) (λ k → hp (narrow fits k) - z * hx (narrow fits k)) obs
    where
    import Data.Fin.Properties as FP
    obs : ∀ k → hp (narrow fits k) - z * hx (narrow fits k) ≈
      check sites (λ i → (p (embed q i) - z) * x (embed q i)) (F.toℕ k)
    obs k = trans (+-cong (hp-ok i) (-‿cong (*-cong refl (hx-ok i))))
      (trans (check-difference xs p z x (F.toℕ i)) (trans (sparse q xs p z x (F.toℕ i) off)
        (reflexive (E.cong (check sites (λ i → (p (embed q i) - z) * x (embed q i))) (FP.toℕ-inject≤ k fits)))))
      where i = narrow fits k
