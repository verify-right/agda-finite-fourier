{-# OPTIONS --safe --without-K #-}
-- Equal coefficient lists have equal evaluations even when vector length
-- equality is carried by different dependent transports.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.VectorListEvaluation (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where
open CommutativeRing R
import Data.Vec.Base as V
import Data.List.Properties as LP
import Relation.Binary.PropositionalEquality as E
import Polynomial.Negacyclic R nf nf-correct as VP

eq-to-rel : ∀ {a b} → a E.≡ b → a ≈ b
eq-to-rel E.refl = refl

eval-map-list-equal : ∀ {A : Set} {m n} (embed : A → Carrier)
  (xs : V.Vec A m) (ys : V.Vec A n) → V.toList xs E.≡ V.toList ys →
  (x : Carrier) → VP.eval (V.map embed xs) x ≈ VP.eval (V.map embed ys) x
eval-map-list-equal embed V.[] V.[] h x = refl
eval-map-list-equal embed V.[] (y V.∷ ys) () x
eval-map-list-equal embed (a V.∷ as) V.[] () x
eval-map-list-equal embed (a V.∷ as) (b V.∷ bs) h x =
  +-cong (eq-to-rel (E.cong embed (LP.∷-injectiveˡ h)))
    (*-cong refl (eval-map-list-equal embed as bs (LP.∷-injectiveʳ h) x))
