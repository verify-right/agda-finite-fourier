{-# OPTIONS --safe --without-K #-}
-- A coefficient-ring butterfly preserves evaluation after embedding into a
-- ring that contains the required roots.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.MappedButterflyEvaluation
  (R S : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x)
  (embed : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (embed-cong : ∀ {a b} → CommutativeRing._≈_ R a b →
    CommutativeRing._≈_ S (embed a) (embed b))
  (embed-add : ∀ a b → CommutativeRing._≈_ S
    (embed (CommutativeRing._+_ R a b)) (CommutativeRing._+_ S (embed a) (embed b)))
  (embed-mul : ∀ a b → CommutativeRing._≈_ S
    (embed (CommutativeRing._*_ R a b)) (CommutativeRing._*_ S (embed a) (embed b)))
  (embed-neg : ∀ a → CommutativeRing._≈_ S
    (embed (CommutativeRing.-_ R a)) (CommutativeRing.-_ S (embed a))) where

open import Agda.Builtin.Nat using (Nat)
import Data.Fin.Base as Fin
import Data.Vec.Base as V
module B = CommutativeRing R
module T = CommutativeRing S
import Order.Period T.*-monoid as Pow
import NTT.VectorButterflyEvaluation R nf nf-correct as BR
import NTT.VectorButterflyEvaluation S (λ x → x) (λ x → T.refl {x = x}) as BS
import Polynomial.Negacyclic S (λ x → x) (λ x → T.refl {x = x}) as VT

map-plus : ∀ {n} z (as bs : V.Vec B.Carrier n) (i : Fin.Fin n) →
  T._≈_ (V.lookup (V.map embed (BR.plus z as bs)) i)
    (V.lookup (BS.plus (embed z) (V.map embed as) (V.map embed bs)) i)
map-plus z (a V.∷ as) (b V.∷ bs) Fin.zero =
  T.trans (embed-cong (nf-correct (B._+_ a (B._*_ z b))))
    (T.trans (embed-add a (B._*_ z b)) (T.+-cong T.refl (embed-mul z b)))
map-plus z (a V.∷ as) (b V.∷ bs) (Fin.suc i) = map-plus z as bs i

map-minus : ∀ {n} z (as bs : V.Vec B.Carrier n) (i : Fin.Fin n) →
  T._≈_ (V.lookup (V.map embed (BR.minus z as bs)) i)
    (V.lookup (BS.minus (embed z) (V.map embed as) (V.map embed bs)) i)
map-minus z (a V.∷ as) (b V.∷ bs) Fin.zero =
  T.trans (embed-cong (nf-correct (B._+_ a (B.-_ (B._*_ z b)))))
    (T.trans (embed-add a (B.-_ (B._*_ z b)))
      (T.+-cong T.refl (T.trans (embed-neg (B._*_ z b)) (T.-‿cong (embed-mul z b)))))
map-minus z (a V.∷ as) (b V.∷ bs) (Fin.suc i) = map-minus z as bs i

positive-root : ∀ {n} z (as bs : V.Vec B.Carrier n) (x : T.Carrier) →
  T._≈_ (Pow._^_ x n) (embed z) →
  T._≈_ (VT.eval (V.map embed (BR.plus z as bs)) x)
    (VT.eval (V.map embed as V.++ V.map embed bs) x)
positive-root z as bs x root =
  T.trans (VT.eval-cong (V.map embed (BR.plus z as bs))
    (BS.plus (embed z) (V.map embed as) (V.map embed bs)) (map-plus z as bs) x)
    (BS.positive-root (embed z) (V.map embed as) (V.map embed bs) x root)

negative-root : ∀ {n} z (as bs : V.Vec B.Carrier n) (x : T.Carrier) →
  T._≈_ (Pow._^_ x n) (T.-_ (embed z)) →
  T._≈_ (VT.eval (V.map embed (BR.minus z as bs)) x)
    (VT.eval (V.map embed as V.++ V.map embed bs) x)
negative-root z as bs x root =
  T.trans (VT.eval-cong (V.map embed (BR.minus z as bs))
    (BS.minus (embed z) (V.map embed as) (V.map embed bs)) (map-minus z as bs) x)
    (BS.negative-root (embed z) (V.map embed as) (V.map embed bs) x root)
