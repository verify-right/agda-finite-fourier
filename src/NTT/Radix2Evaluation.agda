{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import NTT.Radix2Index
module NTT.Radix2Evaluation (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-law : ∀ x → CommutativeRing._≈_ R (nf x) x)
  (b : ℕ) (tw rev : ∀ {k} → Path k → CommutativeRing.Carrier R) where

open CommutativeRing R
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Unit.Base using (⊤)
import Data.Vec.Base as V
import Relation.Binary.PropositionalEquality as E
import Order.Period *-monoid as Pow
import Algebra.Properties.Monoid.Mult *-monoid as MP
import Polynomial.Negacyclic R nf nf-law as VP
import NTT.VectorButterflyEvaluation R nf nf-law as Butterfly
import NTT.Radix2Layers R nf b tw rev as L
import NTT.Radix2Local R nf nf-law as B
open import NTT.VectorBlocks using (lookup-zip)

parent : ∀ {k} → Path (suc k) → Path k
parent (lo p) = p
parent (hi p) = p

Squares : ℕ → Set
Squares k = ∀ (p : Path (suc k)) → L.factorValue p * L.factorValue p ≈ L.factorValue (parent p)

RootSchedule : ℕ → ℕ → Set
RootSchedule k zero = ⊤
RootSchedule k (suc h) = Squares k × RootSchedule (suc k) h

Root : ∀ {k} → ℕ → Path k → Carrier → Set
Root h p x = Pow._^_ x (width b h) ≈ L.factorValue p

ascend : ∀ {k} h → Squares k → (p : Path (suc k)) → ∀ x →
  Root h p x → Root (suc h) (parent p) x
ascend h sq p x root = trans (MP.×-homo-+ x (width b h) (width b h))
  (trans (*-cong root root) (sq p))

-- Insert the intermediate modular reduction appearing on line 12 of
-- Algorithm 41 of FIPS 204 into the vector butterfly of VectorButterflyEvaluation.
zip-eval : ∀ {n} (f g : Carrier → Carrier → Carrier) → (∀ a c → f a c ≈ g a c) →
  (as cs : V.Vec Carrier n) (x : Carrier) → VP.eval (V.zipWith f as cs) x ≈ VP.eval (V.zipWith g as cs) x
zip-eval f g eq as cs x = VP.eval-cong (V.zipWith f as cs) (V.zipWith g as cs) at-index x
  where
  at-index : ∀ i → V.lookup (V.zipWith f as cs) i ≈ V.lookup (V.zipWith g as cs) i
  at-index i rewrite lookup-zip f as cs i | lookup-zip g as cs i = eq _ _

child-eval : ∀ {k} h (a : L.State k (suc h)) (p : Path (suc k)) x → Root h p x →
  VP.eval (L.split h a p) x ≈ VP.eval (a (parent p)) x
child-eval h a (lo p) x root = E.subst (λ t → VP.eval (L.split h a (lo p)) x ≈ VP.eval t x)
  (E.sym (proj₂ (proj₂ (V.splitAt (width b h) (a p)))))
  (trans (zip-eval (L.positive z) (λ u v → nf (u + z * v))
    (λ u v → trans (B.plus-correct z u v) (sym (nf-law _))) as cs x)
    (Butterfly.positive-root z as cs x root))
  where
  z = tw p
  as = L.cut h a (lo p)
  cs = L.cut h a (hi p)
child-eval h a (hi p) x root = E.subst (λ t → VP.eval (L.split h a (hi p)) x ≈ VP.eval t x)
  (E.sym (proj₂ (proj₂ (V.splitAt (width b h) (a p)))))
  (trans (zip-eval (L.negative z) (λ u v → nf (u + (- (z * v))))
    (λ u v → trans (B.minus-correct z u v) (sym (nf-law _))) as cs x)
    (Butterfly.negative-root z as cs x root))
  where
  z = tw p
  as = L.cut h a (lo p)
  cs = L.cut h a (hi p)

-- Propagate a Horner evaluation through every concrete butterfly layer.
forward-eval : ∀ {k} h → RootSchedule k h → (a : L.State k h) (f : Carrier → Carrier) →
  (∀ p x → Root h p x → VP.eval (a p) x ≈ f x) →
  ∀ u x → Root 0 u x → VP.eval (L.forward h a u) x ≈ f x
forward-eval zero sched a f invariant = invariant
forward-eval (suc h) (sq , rest) a f invariant =
  forward-eval h rest (L.split h a) f λ p x root →
  trans (child-eval h a p x root) (invariant (parent p) x (ascend h sq p x root))

-- Every descendant root is also a root of the initial factor.
leaf-law : ∀ {k} h → RootSchedule k h → (property : Carrier → Set) →
  (∀ (p : Path k) x → Root h p x → property x) →
  ∀ (u : Path (end k h)) x → Root 0 u x → property x
leaf-law zero sched property holds = holds
leaf-law (suc h) (sq , rest) property holds =
  leaf-law h rest property λ p x root → holds (parent p) x (ascend h sq p x root)

