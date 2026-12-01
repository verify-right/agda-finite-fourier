{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import NTT.Radix2Index
module NTT.Radix2Separation (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-law : ∀ a → CommutativeRing._≈_ R (nf a) a)
  (tw rev : ∀ {k} → Path k → CommutativeRing.Carrier R) where

open CommutativeRing R
import Data.Fin.Base as F
import Data.Vec.Base as V
import NTT.Radix2Product R nf nf-law tw rev as A
import NTT.Radix2Evaluation R nf nf-law 1 tw rev as EV
import NTT.Radix2Inverse R nf nf-law 1 tw rev as I
import NTT.Radix2Layers R nf 1 tw rev as L
import Polynomial.Negacyclic R nf nf-law as P
import Polynomial.Negacyclic R nf nf-law as VP

separate : ∀ h f → EV.RootSchedule 0 h → I.InverseSchedule 0 h →
  f * I.scale h ≈ 1# → ∀ (a b : A.Poly h) →
  (∀ (p : Path (end 0 h)) → VP.eval a (L.factorValue p) ≈ VP.eval b (L.factorValue p)) → P._≈ᵖ_ a b
separate h f roots inv unit a b proof i = trans (sym (recover a (λ p j → refl) i)) (recover b match i)
  where
  recover : ∀ w → (∀ p j → V.lookup (A.spectrum h a p) j ≈ V.lookup (A.spectrum h w p) j) →
    P._≈ᵖ_ (P.scale f (L.backward h (A.spectrum h a) top)) w
  recover w e = I.scaled-recover h f inv unit (A.input h w) (A.spectrum h a) e top
  match : ∀ p j → V.lookup (A.spectrum h a p) j ≈ V.lookup (A.spectrum h b p) j
  match p F.zero = trans (A.leaf-value h roots a p)
    (trans (proof p) (sym (A.leaf-value h roots b p)))
  match p (F.suc ())
