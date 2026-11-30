{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/Program.agda.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Repair.Program (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R hiding (zero)
open import Fourier.Hermite R
open import Fourier.Vandermonde R
open import Fourier.Repair.Checks R using (lift; Off)
import Fourier.Repair.Local R as Local
import Polynomial.Newton R as N
open import Fourier.Duality R using (LinearEquivalence; Signal; module LinearEquivalence; module Linear)
open import Algebra.FiniteSums R using (sum; sum-cong)
open import Algebra.FinitePowerOrder *-monoid using (_^_)
open import Data.Fin.Base as F using (Fin)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; map)
import Data.Vec.Properties as VP
import Algebra.Properties.Ring ring as Ring
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M

module Coordinates {n} (basis : LinearEquivalence n) where
  open LinearEquivalence basis
  open Linear to-linear using (respects; adds; scales)
  Batch : ℕ → Set
  Batch w = Fin w → Signal n

  private
    zero-law : ∀ ν → to (λ _ → 0#) ν ≈ 0#
    zero-law ν = trans (respects _ _ (λ i → sym (zeroˡ 0#)) ν)
      (trans (scales 0# (λ _ → 0#) ν) (zeroˡ _))
    neg-law : ∀ f ν → to (λ i → - f i) ν ≈ - to f ν
    neg-law f ν = trans (respects _ _ (λ i → sym (Ring.-1*x≈-x (f i))) ν)
      (trans (scales (- 1#) f ν) (Ring.-1*x≈-x _))
    sub-law : ∀ f g ν → to (λ i → f i - g i) ν ≈ to f ν - to g ν
    sub-law f g ν = trans (adds f (λ i → - g i) ν) (+-cong refl (neg-law g ν))

    sum-law : ∀ w (X : Batch w) ν → to (λ i → sum w (λ j → X j i)) ν ≈ sum w (λ j → to (X j) ν)
    sum-law zero X ν = zero-law ν
    sum-law (suc w) X ν = trans (adds (X F.zero) _ ν) (+-cong refl (sum-law w (λ j → X (F.suc j)) ν))

  -- The ordinary-coordinate lift uses the same nodes at every frequency.
  lift-row : ∀ s → Carrier → Batch s → Signal n
  lift-row zero r A i = 0#
  lift-row (suc s) r A i = A F.zero i + r * lift-row s r (λ j → A (F.suc j)) i

  private
    lift-law : ∀ {s} (a : Vec Carrier s) r A ν → (∀ j → to (A j) ν ≈ lookup a j) →
      to (lift-row s r A) ν ≈ N.eval a r
    lift-law [] r A ν eq = zero-law ν
    lift-law (a ∷ as) r A ν eq = trans (adds (A F.zero) _ ν)
      (+-cong (eq F.zero) (trans (scales r _ ν) (*-cong refl (lift-law as r (λ j → A (F.suc j)) ν (λ j → eq (F.suc j))))))
    eval-scale : ∀ {s} z (a : Vec Carrier s) r → N.eval (map (z *_) a) r ≈ z * N.eval a r
    eval-scale z [] r = sym (zeroʳ z)
    eval-scale z (a ∷ as) r = trans (+-cong refl (trans (*-cong refl (eval-scale z as r)) (M.x∙yz≈y∙xz r z _)))
      (sym (distribˡ z a _))

  module Repair {w s} (nodes : Vec Carrier w) (order : ℕ) (u : Carrier)
    (P : Batch w → Batch w) (p : Fin n → Fin w → Carrier) (z : Fin n → Carrier)
    (bad : Fin n → Local.At.Exceptions {s = s} nodes) where

    private
      module T (ν : Fin n) = Local.At.With nodes order u (p ν) (z ν) (bad ν)
      H : Batch w → Batch s
      H X h i = check nodes (λ j → X j i) (F.toℕ h)

      H-law : ∀ X h ν → to (H X h) ν ≈ check nodes (λ j → to (X j) ν) (F.toℕ h)
      H-law X h ν = trans (sum-law w (λ j i → (lookup nodes j ^ F.toℕ h) * X j i) ν)
        (sum-cong w _ _ (λ j → scales (lookup nodes j ^ F.toℕ h) (X j) ν))

      iterate : ℕ → Batch w → Batch w
      iterate zero X = X
      iterate (suc m) X = P (iterate m X)

    module Run (X : Batch w) where
      px = P X
      hp = H px
      hx = H X

      -- The table's only inputs are the two blocks of s transformed checks.
      a : Fin n → Vec Carrier s
      a ν = T.first ν (λ h → to (hp h) ν) (λ h → to (hx h) ν)

      A B : Batch s
      A h = from (λ ν → lookup (a ν) h)
      B h = from (λ ν → z ν * lookup (a ν) h)

      Z FZ : Batch w
      Z j = lift-row s (lookup nodes j) A
      FZ j = lift-row s (lookup nodes j) B

      private
        high = iterate order px
        pz = P Z
        g : Batch w
        g j i = px j i + (- u) * (high j i - px j i)

      output : Batch w
      output j i = (g j i - pz j i) + FZ j i

      module Proof (units : u * nat order ≈ 1#) (roots : ∀ ν → z ν ^ order ≈ 1#)
        (diagonal : ∀ Y j ν → to (P Y j) ν ≈ p ν j * to (Y j) ν)
        (agrees : ∀ ν → Off (Local.At.Exceptions.rows (bad ν)) (λ i → p ν i ≈ z ν)) where
        private
          iter-law : ∀ m Y j ν → to (iterate m Y j) ν ≈ (p ν j ^ m) * to (Y j) ν
          iter-law zero Y j ν = sym (*-identityˡ _)
          iter-law (suc m) Y j ν = trans (diagonal (iterate m Y) j ν)
            (trans (*-cong refl (iter-law m Y j ν)) (sym (*-assoc _ _ _)))

          g-law : ∀ j ν → to (g j) ν ≈ filter order u (p ν j) * to (X j) ν
          g-law j ν = trans (adds (px j) _ ν)
            (trans (+-cong (diagonal X j ν) (trans (scales (- u) _ ν)
              (*-cong refl (trans (sub-law (high j) (px j) ν) (+-cong high-eq (-‿cong (diagonal X j ν)))))))
            (trans (+-cong refl (*-cong refl (trans (+-cong refl (Ring.-‿distribˡ-* y x)) (sym (distribʳ x _ _)))))
              (trans (+-cong refl (sym (*-assoc (- u) _ x))) (sym (distribʳ x y _)))))
            where
            y = p ν j
            x = to (X j) ν
            high-eq = trans (iter-law order px j ν) (trans (*-cong refl (diagonal X j ν)) (M.x∙yz≈yx∙z (y ^ order) y x))

          z-law : ∀ j ν → to (Z j) ν ≈ lift nodes (a ν) j
          z-law j ν = lift-law (a ν) _ A ν (λ h → right (λ k → lookup (a k) h) ν)
          fz-law : ∀ j ν → to (FZ j) ν ≈ z ν * lift nodes (a ν) j
          fz-law j ν = trans (lift-law (map (z ν *_) (a ν)) _ B ν (λ h → trans (right (λ k → z k * lookup (a k) h) ν)
            (reflexive (Relation.Binary.PropositionalEquality.sym (VP.lookup-map h (z ν *_) (a ν)))))) (eval-scale (z ν) (a ν) _)
            where import Relation.Binary.PropositionalEquality

        spectrum : ∀ j ν → to (output j) ν ≈ z ν * to (X j) ν
        spectrum j ν = trans (adds (λ i → g j i - pz j i) (FZ j) ν)
          (trans (+-cong (trans (sub-law (g j) (pz j) ν) (+-cong (g-law j ν)
            (-‿cong (trans (diagonal Z j ν) (*-cong refl (z-law j ν)))))) (fz-law j ν))
            (T.correct ν (agrees ν) units (roots ν) (λ k → to (X k) ν) _ _ hp-ok (λ h → H-law X h ν) j))
          where
          hp-ok = λ h → trans (H-law px h ν) (sum-cong w _ _ (λ k → *-cong refl (diagonal X k ν)))

        exact : ∀ j i → output j i ≈ from (λ ν → z ν * to (X j) ν) i
        exact j i = trans (sym (left (output j) i)) (Linear.respects from-linear _ _ (spectrum j) i)
