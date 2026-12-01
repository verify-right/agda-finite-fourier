{-# OPTIONS --safe --without-K #-}
-- Negacyclic coefficient folding remains correct after an additive map into
-- another ring. This includes evaluation in an extension ring.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.MappedConvolutionFold
  (R S : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x)
  (embed : CommutativeRing.Carrier R → CommutativeRing.Carrier S)
  (embed-cong : ∀ {a b} → CommutativeRing._≈_ R a b →
    CommutativeRing._≈_ S (embed a) (embed b))
  (embed-sub : ∀ a b → CommutativeRing._≈_ S
    (embed (CommutativeRing._+_ R a (CommutativeRing.-_ R b)))
    (CommutativeRing._+_ S (embed a) (CommutativeRing.-_ S (embed b)))) where

open import Agda.Builtin.Nat using (Nat)
import Data.Fin.Base as Fin
import Data.Vec.Base as V
module B = CommutativeRing R
module T = CommutativeRing S
import Polynomial.Negacyclic R nf nf-correct as P
import Polynomial.Negacyclic R nf nf-correct as Conv
import Polynomial.Negacyclic R nf nf-correct as VB
import Polynomial.Negacyclic S (λ x → x) (λ x → T.refl) as VT
import Order.Period T.*-monoid as Pow

map-cong : ∀ {n} (as bs : P.Poly n) → P._≈ᵖ_ as bs → (i : Fin.Fin n) →
  T._≈_ (V.lookup (V.map embed as) i) (V.lookup (V.map embed bs) i)
map-cong (a V.∷ as) (b V.∷ bs) h Fin.zero = embed-cong (h Fin.zero)
map-cong (a V.∷ as) (b V.∷ bs) h (Fin.suc i) = map-cong as bs (λ j → h (Fin.suc j)) i

map-reduce : ∀ {n} (as bs : P.Poly n) (i : Fin.Fin n) →
  T._≈_ (V.lookup (V.map embed (VB.reduce as bs)) i)
    (V.lookup (VT.reduce (V.map embed as) (V.map embed bs)) i)
map-reduce (a V.∷ as) (b V.∷ bs) Fin.zero =
  T.trans (embed-cong (nf-correct (B._+_ a (B.-_ b)))) (embed-sub a b)
map-reduce (a V.∷ as) (b V.∷ bs) (Fin.suc i) = map-reduce as bs i

mapped-mul-reduction : ∀ {n} (a b : P.Poly n) (i : Fin.Fin n) →
  T._≈_ (V.lookup (V.map embed (P.mul a b)) i)
    (V.lookup (VT.reduce (V.map embed (Conv.low a b)) (V.map embed (Conv.high a b))) i)
mapped-mul-reduction a b i =
  T.trans (map-cong (P.mul a b) (VB.reduce (Conv.low a b) (Conv.high a b))
    (Conv.mul-is-reduction a b) i) (map-reduce (Conv.low a b) (Conv.high a b) i)

eval-mul-as-convolution : ∀ {n} (a b : P.Poly n) (x : T.Carrier) →
  T._≈_ (Pow._^_ x n) (T.-_ T.1#) →
  T._≈_ (VT.eval (V.map embed (P.mul a b)) x)
    (VT.eval (V.map embed (Conv.low a b) V.++ V.map embed (Conv.high a b)) x)
eval-mul-as-convolution a b x root =
  T.trans (VT.eval-cong (V.map embed (P.mul a b))
    (VT.reduce (V.map embed (Conv.low a b)) (V.map embed (Conv.high a b)))
    (mapped-mul-reduction a b) x)
    (VT.eval-negacyclic (V.map embed (Conv.low a b)) (V.map embed (Conv.high a b)) x root)
