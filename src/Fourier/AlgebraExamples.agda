{-# OPTIONS --safe --without-K #-}
-- Examples over F₁₇: completeness of the character tables of C₂ and C₄,
-- the complete character table of C₂ × C₂ (a Walsh transform), and its
-- spectrum of the ramp 2x + y.
module Fourier.AlgebraExamples where

import Modular.Ring 15 as R
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)
import Fourier.PrimeCyclic 15 (from-yes (prime? 17)) 1 as P4
open import Fourier.Duality R.commutativeRing
open import Fourier.CyclicGroup 1 using (cyclic)
import Fourier.Cyclic R.commutativeRing 1 as C
import Fourier.CyclicDual R.commutativeRing 1 as DC
import Fourier.CyclicDual R.commutativeRing 3 as D4
import Fourier.ProductTable R.commutativeRing as P
open import Fourier.Pairing R.commutativeRing
import Data.Fin.Base as F
import Data.Nat.Base as N
import Data.Vec.Base as V
open import Data.Product.Base using (Σ)
open import Fourier.Characters R.commutativeRing
import Prime.Field 15 (from-yes (prime? 17)) as Res
import Order.Modular 15 as Pow
import Relation.Binary.PropositionalEquality as E
open import Modular.Base using (normalize)
open import Fourier.Inversion R.commutativeRing using (transform)
open import Fourier.Examples using (four) public

module Two = C.Root 16 E.refl
module Dual2 = DC.RootDual 16 E.refl
module Dual4 = D4.RootDual 4 E.refl
enum2 = Dual2.enumerate (Pow.exact-dyadic 16 0 E.refl (λ ())) P4.regular 9 E.refl Res._≈?_ (λ ())
enum4 = Dual4.enumerate (Pow.exact-dyadic 4 1 E.refl (λ ())) P4.regular 13 E.refl Res._≈?_ (λ ())
module Square = P.Axes cyclic cyclic
rows = Bicharacter.row Two.table
module Walsh = Square.Tables rows rows
all-square = Walsh.complete enum2 enum2

ramp : F.Fin 2 → F.Fin 2 → N.ℕ
ramp x y = 2 N.* F.toℕ x N.+ F.toℕ y
spectrum = V.tabulate (λ i → V.tabulate (λ j → normalize 15 (transform Walsh.K (λ x → transform Walsh.L (ramp x) j) i)))

square-spectrum : spectrum E.≡ (6 V.∷ 15 V.∷ V.[]) V.∷ (13 V.∷ 0 V.∷ V.[]) V.∷ V.[]
square-spectrum = E.refl
