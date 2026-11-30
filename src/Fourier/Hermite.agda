{-# OPTIONS --safe --without-K #-}
-- Second-order Hermite factorization for the power filter.
-- The curvature is a division-free second divided difference of X^(suc n) at z,z,x.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Hermite (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
import Algebra.Properties.Ring ring as Ring
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as A
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M
import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring as S
open S using (solve; _:=_; _:+_; _:*_)
import Algebra.Properties.Monoid.Mult *-monoid as Power

infixr 8 _^_
_^_ : Carrier → ℕ → Carrier
x ^ n = n Power.× x
import Algebra.Properties.Monoid.Mult +-monoid as Sum

-- The ring numeral n, as the standard library's n-fold sum n × 1#.
nat : ℕ → Carrier
nat n = n Sum.× 1#

restore : ∀ x z → z + (x - z) ≈ x
restore x z = trans (A.x∙yz≈y∙xz z x (- z)) (trans (+-cong refl (-‿inverseʳ z)) (+-identityʳ x))

remove : ∀ x d → (x + d) - x ≈ d
remove x d = trans (A.xy∙z≈xz∙y x d (- x)) (trans (+-cong (-‿inverseʳ x) refl) (+-identityˡ d))

slope : ℕ → Carrier → Carrier
slope zero z = 0#
slope (suc n) z = z ^ n + z * slope n z

curvature : ℕ → Carrier → Carrier → Carrier
curvature zero z x = 0#
curvature (suc n) z x = slope n z + x * curvature n z x

slope-power : ∀ n z → slope (suc n) z ≈ nat (suc n) * (z ^ n)
slope-power zero z = trans (+-cong refl (zeroʳ z)) (sym (*-identityʳ (1# + 0#)))
slope-power (suc n) z = trans (+-cong refl (*-cong refl (slope-power n z)))
  (trans (+-cong (sym (*-identityˡ _)) (M.x∙yz≈y∙xz z (nat (suc n)) (z ^ n))) (sym (distribʳ _ 1# (nat (suc n)))))

private
  expand : ∀ z e v a c →
    (z + e) * (v + (e * a + (e * e) * c)) ≈
    z * v + (e * (v + z * a) + (e * e) * (a + (z + e) * c))
  expand = solve 5 (λ z e v a c →
    (z :+ e) :* (v :+ (e :* a :+ (e :* e) :* c)) :=
    z :* v :+ (e :* (v :+ z :* a) :+ (e :* e) :* (a :+ (z :+ e) :* c))) refl

taylor : ∀ n x z → let e = x - z in
  x ^ n ≈ z ^ n + (e * slope n z + (e * e) * curvature n z x)
taylor zero x z = sym (trans (+-cong refl (trans (+-cong (zeroʳ _) (zeroʳ _)) (+-identityˡ _))) (+-identityʳ _))
taylor (suc n) x z = trans (*-cong (sym (restore x z)) (taylor n x z))
  (trans (expand z e (z ^ n) (slope n z) (curvature n z x))
    (+-cong refl (+-cong refl (*-cong refl (+-cong refl (*-cong (restore x z) refl))))))
  where e = x - z

filter : ℕ → Carrier → Carrier → Carrier
filter n u x = x + (- u) * (x ^ suc n - x)

quotient : ℕ → Carrier → Carrier → Carrier → Carrier
quotient n u z x = (- u) * curvature (suc n) z x

factor : ∀ n u z → u * nat n ≈ 1# → z ^ n ≈ 1# → ∀ x →
  filter n u x ≈ z + (x - z) * (quotient n u z x * (x - z))
factor n u z un root x =
  trans (+-cong (sym (restore x z)) (*-cong refl diff))
  (trans (+-cong refl (distribˡ (- u) (e * nat n) ((e * e) * c)))
  (trans (+-cong refl (+-cong linear left-scale))
    (trans (+-assoc z e _) (+-cong refl (trans (sym (+-assoc e (- e) _))
      (trans (+-cong (-‿inverseʳ e) refl) (+-identityˡ _)))))))
  where
  e = x - z
  c = curvature (suc n) z x
  reassoc : ∀ z e n c → z + (e * (1# + n) + (e * e) * c) ≈ (z + e) + (e * n + (e * e) * c)
  reassoc z e n c = trans (+-cong refl (+-cong (trans (distribˡ e 1# n) (+-cong (*-identityʳ e) refl)) refl))
    (trans (+-cong refl (+-assoc e _ _)) (sym (+-assoc z e _)))
  pow-expand = trans (taylor (suc n) x z)
    (trans (+-cong (trans (*-cong refl root) (*-identityʳ z))
             (+-cong (*-cong refl (trans (slope-power n z) (trans (*-cong refl root) (*-identityʳ _)))) refl))
    (trans (reassoc z e (nat n) c) (+-cong (restore x z) refl)))
  diff = trans (+-cong pow-expand refl) (remove x _)
  linear : (- u) * (e * nat n) ≈ - e
  linear = trans (sym (Ring.-‿distribˡ-* u (e * nat n)))
    (-‿cong (trans (M.x∙yz≈y∙xz u e (nat n)) (trans (*-cong refl un) (*-identityʳ e))))
  left-scale : (- u) * ((e * e) * c) ≈ e * (((- u) * c) * e)
  left-scale = solve 3 (λ a e c → a :* ((e :* e) :* c) := e :* ((a :* c) :* e)) refl (- u) e c

