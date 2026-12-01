{-# OPTIONS --safe --without-K #-}
-- Turn a residue theorem into literal equality of canonical coefficient
-- vectors. No canonicality premise is imposed on the inputs.
open import Data.Nat.Base using (ℕ; _*_; _<_)
open import NTT.Radix2Index
module NTT.Radix2Modular (m : ℕ) (entry : ℕ → ℕ) where
import Data.Vec.Properties

import Data.Vec.Base as V
import Data.Fin.Base as F
import Relation.Binary.PropositionalEquality as E
open import Modular.Base using (normalize)
import Modular.Ring m as R
import Modular.Ring m as Res
import NTT.Radix2Certificates as Cert
module T = Cert.Table m 1 entry
import NTT.Radix2Product
module A = NTT.Radix2Product R.commutativeRing (normalize m) R.remainder-idem T.tw T.rev
import Polynomial.Negacyclic
module P = Polynomial.Negacyclic R.commutativeRing (normalize m) R.remainder-idem
open import NTT.DoubleScale R.commutativeRing (normalize m) R.remainder-idem using (lookup-map)

vec-ext : ∀ {n} (a b : V.Vec ℕ n) → (∀ i → V.lookup a i E.≡ V.lookup b i) → a E.≡ b
vec-ext V.[] V.[] eq = E.refl
vec-ext (a V.∷ as) (b V.∷ bs) eq =
  E.cong₂ V._∷_ (eq F.zero) (vec-ext as bs (λ i → eq (F.suc i)))

scale-bound : ∀ {n} f (a : V.Vec ℕ n) i → V.lookup (P.scale f a) i < Res.p
scale-bound f a i rewrite lookup-map (λ x → normalize m (f * x)) a i = Res.normalize-bounded (f * V.lookup a i)

mul-bound : ∀ {n} (a b : V.Vec ℕ n) i → V.lookup (P.mul a b) i < Res.p
mul-bound a b i rewrite Data.Vec.Properties.lookup∘tabulate (λ j → normalize m (P.coefficient a b j)) i =
  Res.normalize-bounded (P.coefficient a b i)

opaque
  unfolding A.invNTT
  product-exact : ∀ h f → T.E.RootSchedule 0 h → T.I.InverseSchedule 0 h →
    R._≈_ (f * T.I.scale h) 1 → (a b : A.Poly h) →
    A.invNTT h f (A.multiplyNTT (A.ntt h a) (A.ntt h b)) E.≡ P.mul a b
  product-exact h f roots inv unit a b = vec-ext (A.product h f a b) (P.mul a b)
    λ i → Res.canonical-unique (V.lookup (A.product h f a b) i) (V.lookup (P.mul a b) i)
      (scale-bound f (T.L.backward h (A.unpackDense h (A.multiplyNTT (A.ntt h a) (A.ntt h b))) top) i)
      (mul-bound a b i) (A.product-correct h f roots inv unit a b i)

