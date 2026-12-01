{-# OPTIONS --safe --without-K #-}
-- The quotient filter for C₄ → C₂ over F₁₇: averaging the two characters
-- pulled back from C₂ gives the indicator (1, 0, 1, 0) of the kernel.
module Fourier.ParityFilter where

import Data.Nat.Base
import Data.Fin.Base as F
import Data.Fin.Properties as FP
import Data.Vec.Base as V
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable using (from-yes)
import Relation.Binary.PropositionalEquality as E
import Fourier.CyclicGroup 3 as G
import Fourier.CyclicGroup 1 as Q
import Modular.Ring 15 as R
open import Fourier.AlgebraExamples using (module Two; module Dual2; enum2)
open import Fourier.Pairing R.commutativeRing
open import Fourier.Separation R.commutativeRing
open import Data.Nat.Primality using (prime?)
import Fourier.PrimeCyclic 15 (from-yes (prime? 17)) 1 as Field
import Order.Modular 15 as Pow
open import Fourier.QuotientFilter R.commutativeRing
open import Algebra.FiniteSums R.commutativeRing
open import Modular.Base using (normalize)

π = λ (i : F.Fin 4) → Q.wrap (F.toℕ i)
rep = λ (a : F.Fin 2) → G.wrap (F.toℕ a)
module Filter = Quotient G.cyclic Q.cyclic Q.cyclic π rep
  (from-yes (FP.all? (λ a → π (rep a) FP.≟ a))) E.refl
  (from-yes (FP.all? (λ x → FP.all? (λ y → π (x G.⊕ y) FP.≟ (π x Q.⊕ π y))))) Two.table

exact = Pow.exact-dyadic 16 0 E.refl (λ ())
module Sep = Domain Q.cyclic Q.cyclic Two.table Field.regular
columns = Sep.columns (λ x y apart → Q.wrap 1 , λ eq → apart (Two.injective exact x y
  (E.trans (E.sym (Two.generator x)) (E.trans (Two.swap x (Q.wrap 1))
    (E.trans eq (E.trans (Two.swap (Q.wrap 1) y) (Two.generator y)))))))
covers = Filter.all-trivial enum2
unique = Filter.distinct-pulls (Dual2.unique exact)
average-even = Filter.average columns 9 E.refl

computed : V.tabulate (λ x → normalize 15 (9 Data.Nat.Base.* sum 2 (λ k → Two.K k (π x))))
  E.≡ 1 V.∷ 0 V.∷ 1 V.∷ 0 V.∷ V.[]
computed = E.refl
