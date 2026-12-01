{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Nat using (Nat)
module NTT.ResidueNegacyclic (k : Nat) where
import Data.Vec.Properties
import Data.Vec.Base as V
import Data.Nat.Base
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Modular.Base using (normalize)
import Modular.Ring k as F
import Modular.Ring k as Res
import Polynomial.Negacyclic F.commutativeRing (normalize k) F.remainder-idem as P
import Polynomial.NegacyclicLaws F.commutativeRing (normalize k) F.remainder-idem as B

mul-normalize-exact : ∀ {n} (a b : P.Poly n) (i : Fin.Fin n) →
  V.lookup (P.mul (P.normalize a) (P.normalize b)) i ≡ V.lookup (P.mul a b) i
mul-normalize-exact a b i = Res.canonical-unique
  (V.lookup (P.mul (P.normalize a) (P.normalize b)) i) (V.lookup (P.mul a b) i)
  (bound (P.normalize a) (P.normalize b) i) (bound a b i) (B.mul-normalize a b i)
  where
  bound : ∀ {m} (x y : P.Poly m) (j : Fin.Fin m) →
    Data.Nat.Base._<_ (V.lookup (P.mul x y) j) Res.p
  bound x y j rewrite Data.Vec.Properties.lookup∘tabulate (λ u → normalize k (P.coefficient x y u)) j =
    Res.normalize-bounded (P.coefficient x y j)
