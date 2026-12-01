{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Twiddle (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
import Data.Fin.Base as F
open import Data.Product.Base using (_,_)
open import NTT.QuadraticPair using (pair)
import Fourier.Two R as T
import Fourier.Inversion R as FT
open import Fourier.Butterfly R using (read; transform-cong)
import NTT.Butterfly R as B
import NTT.Radix2Local R (λ x → x) (λ _ → refl) as Local
import Algebra.Properties.Ring ring as RP
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M

D = FT.transform T.K
lo = F.zero {1}
hi = F.suc (F.zero {0})

plus : ∀ f → D f lo ≈ f lo + f hi
plus f = +-cong (*-identityˡ _) (trans (+-cong (*-identityˡ _) refl) (+-identityʳ _))

minus : ∀ f → D f hi ≈ f lo + (- f hi)
minus f = +-cong (*-identityˡ _) (trans (+-cong (RP.-1*x≈-x _) refl) (+-identityʳ _))

double : ∀ a → T.two * a ≈ a + a
double a = trans (distribʳ a 1# 1#) (+-cong (*-identityˡ a) (*-identityˡ a))

-- The forward circuit is D after the input scaling diag(1,z).
forward : ∀ z a b i →
  read (B.forward z (pair a b)) i ≈ D (read (pair a (z * b))) i
forward z a b F.zero = sym (plus (read (pair a (z * b))))
forward z a b (F.suc F.zero) = sym (minus (read (pair a (z * b))))

-- The reverse circuit is diag(1,-zi) after D. Its sign comes from v-u.
roundtrip : ∀ z zi a b → zi * z ≈ (- 1#) →
  B.inverseUnscaled zi (B.forward z (pair a b)) B.≈pair pair (a + a) (b + b)
roundtrip z zi a b unit = low , high
  where
  f = read (pair a (z * b))
  out = read (B.forward z (pair a b))
  back : ∀ i → D out i ≈ T.two * f i
  back i = trans (transform-cong out (D f) (forward z a b) i) (T.roundtrip f i)
  low = trans (sym (plus out)) (trans (back lo) (double a))
  diff = trans (sym (Local.swap-sign (out lo) (out hi)))
    (-‿cong (trans (sym (minus out)) (back hi)))
  high = trans (*-cong refl diff)
    (trans (*-cong refl (RP.-‿distribʳ-* T.two (z * b)))
    (trans (M.x∙yz≈y∙xz zi T.two (- (z * b)))
    (trans (*-cong refl (B.inverse-times z zi b unit)) (double b))))
