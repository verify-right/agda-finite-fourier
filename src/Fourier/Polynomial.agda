{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Polynomial (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where

open CommutativeRing R
open import Data.Nat.Base as N using (ℕ)
import Data.Vec.Base as V
import Data.Fin.Base as F
open import Algebra.FiniteSums R
import Order.Period *-monoid as P
import Polynomial.Negacyclic R nf correct as VPoly
open import Fourier.Power *-commutativeMonoid using (power-product)

-- Convert the actual NTT development's Horner evaluation into a row of a matrix.
dense : ∀ {n} (a : V.Vec Carrier n) x →
  VPoly.eval a x ≈ sum n (λ i → P._^_ x (F.toℕ i) * V.lookup a i)
dense V.[] x = refl
dense {N.suc n} (a V.∷ as) x = +-cong (sym (*-identityˡ a))
  (trans (*-cong refl (dense as x))
  (trans (sym (sum-mulˡ n x (λ i → P._^_ x (F.toℕ i) * V.lookup as i)))
  (sum-cong n _ _ (λ i → sym (*-assoc x (P._^_ x (F.toℕ i)) (V.lookup as i))))))

twisted : ∀ {n} (a : V.Vec Carrier n) z x →
  VPoly.eval a (x * z) ≈ sum n
    (λ i → P._^_ x (F.toℕ i) * (P._^_ z (F.toℕ i) * V.lookup a i))
twisted {n} a z x = trans (dense a (x * z))
  (sum-cong n _ _ (λ i → trans (*-cong (power-product x z (F.toℕ i)) refl)
    (*-assoc _ _ (V.lookup a i))))

import Algebra.Properties.Monoid.Mult *-monoid as Powers
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality

eval-cong-point : ∀ {n} (a : V.Vec Carrier n) {x y} → x ≈ y → VPoly.eval a x ≈ VPoly.eval a y
eval-cong-point V.[] eq = refl
eval-cong-point (a V.∷ as) eq = +-cong refl (*-cong eq (eval-cong-point as eq))

odd-point : ∀ z r → P._^_ z (2 N.* r N.+ 1) ≈ P._^_ (P._^_ z 2) r * z
odd-point z r = trans (Powers.×-homo-+ z (2 N.* r) 1)
  (*-cong (trans (Powers.×-congˡ (NP.*-comm 2 r)) (sym (Powers.×-assocˡ z r 2))) (Powers.×-homo-1 z))

odd-row : ∀ {n} (a : V.Vec Carrier n) z r →
  VPoly.eval a (P._^_ z (2 N.* r N.+ 1)) ≈ sum n (λ j →
    P._^_ (P._^_ z 2) (r N.* F.toℕ j) * (P._^_ z (F.toℕ j) * V.lookup a j))
odd-row {n} a z r = trans (eval-cong-point a (odd-point z r))
  (trans (twisted a z (P._^_ w r))
  (sum-cong n _ _ (λ j → *-cong (trans (Powers.×-assocˡ w (F.toℕ j) r)
    (Powers.×-congˡ (NP.*-comm (F.toℕ j) r))) refl)))
  where w = P._^_ z 2

-- Keep the index size symbolic during transport to a permuted Fourier row.
odd-forward : ∀ {n} (a : V.Vec Carrier n) z r (k : F.Fin n) point result →
  result ≈ VPoly.eval a point → point ≈ P._^_ z (2 N.* r N.+ 1) →
  F.toℕ k Relation.Binary.PropositionalEquality.≡ r →
  result ≈ sum n (λ j → P._^_ (P._^_ z 2) (F.toℕ k N.* F.toℕ j) *
    (P._^_ z (F.toℕ j) * V.lookup a j))
odd-forward a z .(F.toℕ k) k point result prior split Relation.Binary.PropositionalEquality.refl =
  trans prior (trans (eval-cong-point a split) (odd-row a z (F.toℕ k)))

import Fourier.Inversion R as FT

-- Express a circuit's row using its named kernel and coefficient map.
-- The finite sum is transported once, at abstract dimension n.
evaluation-transform : ∀ {n} (a : V.Vec Carrier n) z r (k : F.Fin n) point result
  (kernel : F.Fin n → F.Fin n → Carrier) (f : F.Fin n → Carrier) →
  result ≈ VPoly.eval a point → point ≈ P._^_ z (2 N.* r N.+ 1) →
  (∀ j → P._^_ (P._^_ z 2) (r N.* F.toℕ j) * (P._^_ z (F.toℕ j) * V.lookup a j)
    ≈ kernel k j * f j) → result ≈ FT.transform kernel f k
evaluation-transform {n} a z r k point result kernel f prior split entries = trans prior
  (trans (eval-cong-point a split) (trans (odd-row a z r) (sum-cong n _ _ entries)))
