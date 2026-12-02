{-# OPTIONS --safe --without-K #-}
-- Evaluate the inverse of an *arbitrary* ML-DSA spectrum at every leaf.
-- ExpandA samples in the frequency domain, so a left inverse alone is
-- insufficient for the signing equations.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import NTT.Radix2Index
module NTT.Radix2Synthesis (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (law : ∀ a → CommutativeRing._≈_ R (nf a) a)
  (tw rev : ∀ {k} → Path k → CommutativeRing.Carrier R) where

open CommutativeRing R
import Algebra.Properties.Monoid *-monoid as MonoidP
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Fin.Base as F
import Data.Vec.Base as V
import Relation.Binary.PropositionalEquality as E
import Algebra.Properties.Ring as RP
import Algebra.Properties.CommutativeSemigroup as CS
import NTT.Butterfly R as Butterfly
module Ring = RP ring
module Times = CS *-commutativeSemigroup
import NTT.Radix2Local R nf law as Local
import NTT.Radix2Inverse R nf law 1 tw rev as I
import NTT.Radix2Layers R nf 1 tw rev as L
import NTT.Radix2Product R nf law tw rev as A
import NTT.Radix2Evaluation R nf law 1 tw rev as EV
import Polynomial.Negacyclic R nf law as VP
import Polynomial.Negacyclic R nf law as P
import NTT.VectorBlocks as B
open import NTT.VectorBlocks using (lookup-zip)

pair : ∀ z w s a b u v → w * z ≈ (- 1#) →
  a ≈ s * L.sum w u v → b ≈ s * L.difference w u v →
  (L.positive z a b ≈ (s + s) * u) × (L.negative z a b ≈ (s + s) * v)
pair z w s a b u v inv ha hb = plus , minus
  where
  d = u + (- v)
  base = trans ha (*-cong refl (law (u + v)))
  unit : z * (- w) ≈ 1#
  unit = trans (*-comm z (- w)) (trans (sym (Ring.-‿distribˡ-* w z))
    (trans (-‿cong inv) (Ring.-‿involutive 1#)))
  zb : z * b ≈ s * d
  zb = trans (*-cong refl (trans hb (*-cong refl
    (trans (law ((- w) * nf d)) (*-cong refl (law d))))))
    (trans (Times.x∙yz≈y∙xz z s ((- w) * d)) (*-cong refl
      (MonoidP.cancelˡ unit d)))
  plus = trans (Local.plus-correct z a b) (trans (+-cong base zb)
    (trans (sym (distribˡ s (u + v) d)) (trans (*-cong refl
      (Butterfly.sum-cancel u v)) (Local.double-scale s u))))
  minus = trans (Local.minus-correct z a b) (trans (+-cong base
    (trans (-‿cong zb) (Ring.-‿distribʳ-* s d)))
    (trans (sym (distribˡ s (u + v) (- d))) (trans (*-cong refl
      (trans (+-cong (+-comm u v) (Local.swap-sign u v)) (Butterfly.sum-cancel v u))) (Local.double-scale s v))))

take-scaled : ∀ m {n} s (a b : V.Vec Carrier (m +ℕ n)) → I.Scaled s a b →
  I.Scaled s (V.take m a) (V.take m b)
take-scaled (suc m) s (x V.∷ xs) (y V.∷ ys) eq F.zero = eq F.zero
take-scaled (suc m) s (x V.∷ xs) (y V.∷ ys) eq (F.suc i) = take-scaled m s xs ys (λ j → eq (F.suc j)) i

drop-scaled : ∀ m {n} s (a b : V.Vec Carrier (m +ℕ n)) → I.Scaled s a b →
  I.Scaled s (V.drop m a) (V.drop m b)
drop-scaled zero s a b eq = eq
drop-scaled (suc m) s (x V.∷ xs) (y V.∷ ys) eq = drop-scaled m s xs ys (λ j → eq (F.suc j))

module Split {k} (h : ℕ) (s : Carrier) (a : L.State k (suc h)) (b : L.State (suc k) h)
  (units : ∀ (p : Path k) → rev p * tw p ≈ (- 1#))
  (eq : ∀ p → I.Scaled s (a p) (L.merge h b p)) where

  halves : ∀ p i →
    (L.positive (tw p) (V.lookup (L.cut h a (lo p)) i) (V.lookup (L.cut h a (hi p)) i) ≈ (s + s) * V.lookup (b (lo p)) i) ×
    (L.negative (tw p) (V.lookup (L.cut h a (lo p)) i) (V.lookup (L.cut h a (hi p)) i) ≈ (s + s) * V.lookup (b (hi p)) i)
  halves p i = pair (tw p) (rev p) s _ _ (V.lookup u i) (V.lookup v i) (units p)
    (E.subst (λ z → V.lookup (L.cut h a (lo p)) i ≈ s * z)
      (E.trans (E.cong (λ z → V.lookup z i) (B.take-append l r)) (lookup-zip (L.sum (rev p)) u v i))
      (take-scaled (width 1 h) s (a p) (L.merge h b p) (eq p) i))
    (E.subst (λ z → V.lookup (L.cut h a (hi p)) i ≈ s * z)
      (E.trans (E.cong (λ z → V.lookup z i) (B.drop-append l r)) (lookup-zip (L.difference (rev p)) u v i))
      (drop-scaled (width 1 h) s (a p) (L.merge h b p) (eq p) i))
    where
    u = b (lo p)
    v = b (hi p)
    l = V.zipWith (L.sum (rev p)) u v
    r = V.zipWith (L.difference (rev p)) u v

  step : ∀ p → I.Scaled (s + s) (L.split h a p) (b p)
  step (lo p) i rewrite lookup-zip (L.positive (tw p)) (L.cut h a (lo p)) (L.cut h a (hi p)) i = proj₁ (halves p i)
  step (hi p) i rewrite lookup-zip (L.negative (tw p)) (L.cut h a (lo p)) (L.cut h a (hi p)) i = proj₂ (halves p i)

forward-back : ∀ {k} h s → I.InverseSchedule k h → (a : L.State k h) (b : L.State (end k h) 0) →
  (∀ p → I.Scaled s (a p) (L.backward h b p)) →
  ∀ p → I.Scaled (s * I.scale h) (L.forward h a p) (b p)
forward-back zero s inv a b eq p i = trans (eq p i) (*-cong (sym (*-identityʳ s)) refl)
forward-back (suc h) s (units , inv) a b eq p i = trans
  (forward-back h (s + s) inv (L.split h a) b (Split.step h s a (L.backward h b) units eq) p i)
  (*-cong (trans (distribʳ (I.scale h) s s) (sym (distribˡ s (I.scale h) (I.scale h)))) refl)

opaque
  unfolding A.invNTT
  inverse-eval : ∀ h f → EV.RootSchedule 0 h → I.InverseSchedule 0 h → f * I.scale h ≈ 1# →
    (v : A.Poly h) (p : Path (end 0 h)) → VP.eval (A.invNTT h f v) (L.factorValue p) ≈
      V.lookup (A.unpackDense h v p) F.zero
  inverse-eval h f roots inv unit v p = trans (sym (A.leaf-value h roots (A.invNTT h f v) p))
    (trans (forward-back h f inv (A.input h (A.invNTT h f v)) (A.unpackDense h v) start p F.zero)
      (trans (*-cong unit refl) (*-identityˡ _)))
    where
    start : ∀ p → I.Scaled f (A.input h (A.invNTT h f v) p) (L.backward h (A.unpackDense h v) p)
    start top = P.scale-at f (L.backward h (A.unpackDense h v) top)
