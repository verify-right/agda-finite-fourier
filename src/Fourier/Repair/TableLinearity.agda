{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/TableLinearity.agda.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Repair.TableLinearity (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; _≤_; s≤s)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; zipWith; padRight)
import Data.Vec.Properties as VP
open import Algebra.FiniteSums R using (delta)
import Polynomial.Newton R as N
open import Fourier.Vandermonde R using (dot)
open import Fourier.Repair.Checks R using (module Table; selected; embed; narrow)
open import Fourier.Hermite R using (quotient)
import Fourier.Repair.Local R as L
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as A
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M
import Algebra.Properties.AbelianGroup +-abelianGroup as G
import Algebra.Properties.Ring ring as Ring

module Combination (c : Carrier) where
  mix : Carrier → Carrier → Carrier
  mix x y = x + c * y
  private
    zeros : 0# ≈ mix 0# 0#
    zeros = sym (trans (+-identityˡ _) (zeroʳ c))
    add : ∀ x y u v → mix x y + mix u v ≈ mix (x + u) (y + v)
    add x y u v = trans (A.medial _ _ _ _) (+-cong refl (sym (distribˡ c y v)))
    mul : ∀ a x y → a * mix x y ≈ mix (a * x) (a * y)
    mul a x y = trans (distribˡ a x (c * y)) (+-cong refl (M.x∙yz≈y∙xz a c y))
    neg : ∀ x y → - mix x y ≈ mix (- x) (- y)
    neg x y = trans (sym (G.⁻¹-∙-comm x (c * y))) (+-cong refl (Ring.-‿distribʳ-* c y))

    horner : ∀ {j} (xs ys : Vec Carrier j) r → N.eval (zipWith mix xs ys) r ≈ mix (N.eval xs r) (N.eval ys r)
    horner [] [] r = zeros
    horner (x ∷ xs) (y ∷ ys) r = trans (+-cong refl (trans (*-cong refl (horner xs ys r)) (mul r _ _)))
      (add x y _ _)

    dot-law : ∀ {j} (a : Vec Carrier j) f g h → (∀ i → h i ≈ mix (f i) (g i)) → dot a h ≈ mix (dot a f) (dot a g)
    dot-law [] f g h eq = zeros
    dot-law (a ∷ as) f g h eq = trans (+-cong (trans (*-cong refl (eq F.zero)) (mul a _ _))
      (dot-law as _ _ _ (λ i → eq (F.suc i)))) (add _ _ _ _)

  interpolate-mix : ∀ {j} (rs : Vec Carrier j) (u : N.Units rs) f g h →
    (∀ i → h i ≈ mix (f i) (g i)) → ∀ i →
    lookup (N.interpolate rs u h) i ≈ mix (lookup (N.interpolate rs u f) i) (lookup (N.interpolate rs u g) i)
  interpolate-mix rs u f g h eq i = trans (N.recover rs u h (zipWith mix a b) samples i) (reflexive (VP.lookup-zipWith mix i a b))
    where
    a = N.interpolate rs u f
    b = N.interpolate rs u g
    samples : ∀ k → h k ≈ N.eval (zipWith mix a b) (lookup rs k)
    samples k = trans (eq k) (trans (+-cong (sym (N.at-nodes rs u f k)) (*-cong refl (sym (N.at-nodes rs u g k))))
      (sym (horner a b (lookup rs k))))

  private
    pad : ∀ {j s} (le : j ≤ s) (a b d : Vec Carrier j) →
      (∀ i → lookup d i ≈ mix (lookup a i) (lookup b i)) → ∀ i →
      lookup (padRight le 0# d) i ≈ mix (lookup (padRight le 0# a) i) (lookup (padRight le 0# b) i)
    pad le [] [] [] eq i rewrite VP.lookup-replicate i 0# = zeros
    pad (s≤s le) (a ∷ as) (b ∷ bs) (d ∷ ds) eq F.zero = eq F.zero
    pad (s≤s le) (a ∷ as) (b ∷ bs) (d ∷ ds) eq (F.suc i) = pad le as bs ds (λ k → eq (F.suc k)) i

  module At {s w} (xs : Vec Carrier w) order u p z (bad : L.At.Exceptions {s = s} xs) where
    open L.At.Exceptions bad
    open L.At.With xs order u p z bad using (first)
    open Table xs rows fits units using (amplitudes; sites)
    first-mix : ∀ h k h′ k′ i →
      lookup (first (λ j → mix (h j) (h′ j)) (λ j → mix (k j) (k′ j))) i ≈
      mix (lookup (first h k) i) (lookup (first h′ k′) i)
    first-mix h k h′ k′ = pad fits (interp h k) (interp h′ k′) (interp hh kk)
      (interpolate-mix sites units (vals h k) (vals h′ k′) (vals hh kk) at-site)
      where
      hh = λ j → mix (h j) (h′ j)
      kk = λ j → mix (k j) (k′ j)
      weight = λ t → quotient order u z (p (embed rows t))
      vals = λ a b t → weight t * amplitudes z a b t
      interp = λ a b → N.interpolate sites units (vals a b)
      y = λ a b j → a (narrow fits j) - z * b (narrow fits j)
      diff : ∀ j → y hh kk j ≈ mix (y h k j) (y h′ k′ j)
      diff j = trans (+-cong refl (trans (-‿cong (mul z (k ix) (k′ ix))) (neg _ _)))
        (add (h ix) (h′ ix) (- (z * k ix)) (- (z * k′ ix)))
        where ix = narrow fits j
      at-site : ∀ t → vals hh kk t ≈ mix (vals h k t) (vals h′ k′ t)
      at-site t = trans (*-cong refl (dot-law (N.interpolate sites units (delta t)) (y h k) (y h′ k′) (y hh kk) diff))
        (mul (weight t) _ _)
