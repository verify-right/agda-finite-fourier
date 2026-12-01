{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Unwind (R : CommutativeRing 0ℓ 0ℓ) where
import Data.Vec.Properties

open CommutativeRing R
import Order.Period *-monoid as P
import Algebra.Properties.Monoid.Mult *-monoid as M
open import Fourier.Power *-commutativeMonoid
open import Fourier.Duality R
import Data.Fin.Base as F
import Data.Vec.Base as V
import Relation.Binary.PropositionalEquality as E
import Polynomial.Negacyclic R (λ x → x) (λ _ → refl) as Vector

module Circuit {n} (d : LinearEquivalence n) (z t : Carrier) (inv : z * t ≈ 1#)
  (perm : F.Fin n → F.Fin n) (twice : ∀ i → perm (perm i) E.≡ i) where
  open LinearEquivalence d
  freq = λ (v : V.Vec Carrier n) i → V.lookup v (perm i)
  coeff = λ v i → P._^_ t (F.toℕ i) * from (freq v) i
  dense = λ v → V.tabulate (coeff v)
  twist = λ (a : V.Vec Carrier n) i → P._^_ z (F.toℕ i) * V.lookup a i

  cancel : ∀ v i → twist (dense v) i ≈ from (freq v) i
  cancel v i = trans (E.subst (λ y → twist (dense v) i ≈ P._^_ z j * y)
      (Data.Vec.Properties.lookup∘tabulate (coeff v) i) refl)
    (trans (sym (*-assoc _ _ _)) (trans (*-cong (trans (sym (power-product z t j))
      (trans (M.×-congʳ j inv) (P.unit-power j))) refl) (*-identityˡ _)))
    where j = F.toℕ i

  preimage : (run : V.Vec Carrier n → V.Vec Carrier n) →
    (∀ a i → V.lookup (run a) i ≈ to (twist a) (perm i)) →
    ∀ v i → V.lookup v i ≈ V.lookup (run (dense v)) i
  preimage run forward v i = sym (trans (forward (dense v) i)
    (trans (Linear.respects to-linear _ _ (cancel v) (perm i))
    (trans (right (freq v) (perm i)) (E.subst (λ k → freq v (perm i) ≈ V.lookup v k) (twice i) refl))))

  identify : (run undo : V.Vec Carrier n → V.Vec Carrier n) →
    (∀ a i → V.lookup (run a) i ≈ to (twist a) (perm i)) →
    (∀ v a → (∀ i → V.lookup v i ≈ V.lookup (run a) i) →
       ∀ j → V.lookup (undo v) j ≈ V.lookup a j) →
    ∀ v j → V.lookup (undo v) j ≈ coeff v j
  identify run undo forward recovery v j = trans
    (recovery v (dense v) (preimage run forward v) j)
    (E.subst (λ x → V.lookup (dense v) j ≈ x) (Data.Vec.Properties.lookup∘tabulate (coeff v) j) refl)

  identify-as : (run undo : V.Vec Carrier n → V.Vec Carrier n) →
    (matrix : Signal n → Signal n) (diagonal : V.Vec Carrier n → Signal n) →
    to E.≡ matrix → twist E.≡ diagonal →
    (∀ a i → V.lookup (run a) i ≈ matrix (diagonal a) (perm i)) →
    (∀ v a → (∀ i → V.lookup v i ≈ V.lookup (run a) i) →
       ∀ j → V.lookup (undo v) j ≈ V.lookup a j) →
    ∀ v j → V.lookup (undo v) j ≈ coeff v j
  identify-as run undo _ _ E.refl E.refl = identify run undo
