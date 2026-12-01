{-# OPTIONS --safe --without-K #-}
-- Powers of the quadratic generator u, constructively over any commutative ring.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticPower (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R) where
open CommutativeRing R
open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_*_ to _*ℕ_)
open import Data.Product using (_,_; proj₁; proj₂)
open import NTT.QuadraticPair using (pair)
import NTT.QuadraticRing R _≈?_ w as Q
module QR = CommutativeRing Q.commutativeRingQ
import Order.Period *-monoid as BasePow
import Order.Period QR.*-monoid as PairPow
import Algebra.Properties.Monoid.Mult QR.*-monoid as PM

base : Carrier → Q.K
base x = pair x 0#
u : Q.K
u = pair 0# 1#

base-mul : ∀ a b → Q._≈Q_ (Q._*Q_ (base a) (base b)) (base (a * b))
base-mul a b =
  trans (+-cong refl (trans (*-cong refl (zeroˡ 0#)) (zeroʳ w))) (+-identityʳ (a * b)) ,
  trans (+-cong (zeroʳ a) (zeroˡ b)) (+-identityˡ 0#)

u-square : Q._≈Q_ (Q._*Q_ u u) (base w)
u-square =
  trans (+-cong (zeroˡ 0#) (trans (*-cong refl (*-identityˡ 1#)) (*-identityʳ w))) (+-identityˡ w) ,
  trans (+-cong (zeroˡ 1#) (zeroʳ 1#)) (+-identityˡ 0#)

base-power : ∀ a n → Q._≈Q_ (PairPow._^_ (base a) n) (base (BasePow._^_ a n))
base-power a zero = refl , refl
base-power a (suc n) = Q.transQ (Q.mul-cong (refl , refl) (base-power a n))
  (base-mul a (BasePow._^_ a n))

u-square-power : Q._≈Q_ (PairPow._^_ u 2) (base w)
u-square-power = Q.transQ (Q.mul-cong (refl , refl) (QR.*-identityʳ u)) u-square

u-even-power : (n : Nat) → Q._≈Q_ (PairPow._^_ u (n *ℕ 2)) (base (BasePow._^_ w n))
u-even-power n = Q.transQ
  (QR.sym (PM.×-assocˡ u n 2))
  (Q.transQ (PM.×-congʳ n u-square-power) (base-power w n))

u-even-root : (n : Nat) → BasePow._^_ w n ≈ (- 1#) →
  Q._≈Q_ (PairPow._^_ u (n *ℕ 2)) (base (- 1#))
u-even-root n root = Q.transQ (u-even-power n) (root , refl)
