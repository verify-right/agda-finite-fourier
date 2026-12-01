{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Butterfly (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.Product.Base using (_,_)
open import NTT.QuadraticPair using (Pair; pair)
import Algebra.Properties.Ring as RingProps
import Algebra.Properties.AbelianGroup as GroupProps
import NTT.Butterfly R as B
import Fourier.Two R as T
import Fourier.Inversion R as FT
open import Algebra.FiniteSums R
module RP = RingProps ring
module G = GroupProps +-abelianGroup

read : Pair Carrier → Fin 2 → Carrier
read (pair a b) F.zero = a
read (pair a b) (F.suc F.zero) = b

-- The butterfly at z = 1 is the two-point Fourier transform.
forward-point : (p : Pair Carrier) (i : Fin 2) →
  read (B.forward 1# p) i ≈ FT.transform T.K (read p) i
forward-point (pair a b) F.zero = trans (+-cong refl (*-identityˡ b)) (sym (+-cong (*-identityˡ a)
  (trans (+-cong (*-identityˡ b) refl) (+-identityʳ b))))
forward-point (pair a b) (F.suc F.zero) =
  trans (+-cong refl (-‿cong (*-identityˡ b)))
    (sym (+-cong (*-identityˡ a)
      (trans (+-cong (RP.-1*x≈-x b) refl) (+-identityʳ (- b)))))

transform-cong : (f g : Fin 2 → Carrier) → (∀ i → f i ≈ g i) →
  ∀ i → FT.transform T.K f i ≈ FT.transform T.K g i
transform-cong f g eq i = sum-cong 2 (λ j → T.K i j * f j) (λ j → T.K i j * g j) (λ j → *-cong refl (eq j))

forward-twice : (p : Pair Carrier) (i : Fin 2) →
  read (B.forward 1# (B.forward 1# p)) i ≈ T.two * read p i
forward-twice p i = trans (forward-point (B.forward 1# p) i)
  (trans (transform-cong (read (B.forward 1# p)) (FT.transform T.K (read p))
    (forward-point p) i) (T.roundtrip (read p) i))

-- The inverse butterfly of NTT.Butterfly uses zi = -1 at z = 1.
inverse-as-forward : (p : Pair Carrier) (i : Fin 2) →
  read (B.inverseUnscaled (- 1#) p) i ≈ read (B.forward 1# p) i
inverse-as-forward (pair a b) F.zero = +-cong refl (sym (*-identityˡ b))
inverse-as-forward (pair a b) (F.suc F.zero) =
  trans (RP.-1*x≈-x (b + (- a)))
  (trans (sym (G.⁻¹-∙-comm b (- a)))
  (trans (+-cong refl (RP.-‿involutive a))
  (trans (+-comm (- b) a) (+-cong refl (-‿cong (sym (*-identityˡ b)))))))

-- Corollary of generic Fourier inversion for NTT.Butterfly.
existing-butterfly-roundtrip : ∀ a b →
  B._≈pair_ (B.inverseUnscaled (- 1#) (B.forward 1# (pair a b)))
    (pair (T.two * a) (T.two * b))
existing-butterfly-roundtrip a b =
  trans (inverse-as-forward (B.forward 1# (pair a b)) F.zero)
    (forward-twice (pair a b) F.zero) ,
  trans (inverse-as-forward (B.forward 1# (pair a b)) (F.suc F.zero))
    (forward-twice (pair a b) (F.suc F.zero))
