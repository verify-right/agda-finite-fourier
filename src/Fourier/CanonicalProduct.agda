{-# OPTIONS --safe --without-K #-}
open import Data.Nat.Base using (ℕ)
module Fourier.CanonicalProduct (m : ℕ) (entry : ℕ → ℕ) where

import Data.Vec.Base as V
import Relation.Binary.PropositionalEquality as E
open import Modular.Base using (normalize)
import Modular.Ring m as R
import Modular.Ring m as Rep
open import NTT.Radix2Index
import NTT.Radix2Modular m entry as M
import Fourier.ScheduleInverse R.commutativeRing (normalize m) R.remainder-idem M.T.tw M.T.rev as I
open M using (module A; module T; module P)

opaque
  unfolding A.invNTT
  exact : ∀ h f → T.E.RootSchedule 0 h → T.I.InverseSchedule 0 h →
    R._≈_ (f Data.Nat.Base.* T.I.scale h) 1 → (a b : A.Poly h) →
    A.invNTT h f (A.multiplyNTT (A.ntt h a) (A.ntt h b)) E.≡ P.mul a b
  exact h f roots inv unit a b = M.vec-ext (A.product h f a b) (P.mul a b) λ j →
    Rep.canonical-unique (V.lookup (A.product h f a b) j) (V.lookup (P.mul a b) j)
      (M.scale-bound f (T.L.backward h (A.unpackDense h (A.multiplyNTT (A.ntt h a) (A.ntt h b))) top) j)
      (M.mul-bound a b j) (I.product-correct h f roots inv unit a b j)
