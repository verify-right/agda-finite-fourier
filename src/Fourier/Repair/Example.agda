{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/Example.agda.
module Fourier.Repair.Example where

open import Data.Nat.Base using (ℕ; z≤n; s≤s)
open import Data.Integer.Base using (+_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Level using (lift)
import Data.Vec.Properties as VP
import Relation.Binary.PropositionalEquality as E
import Algebra.ModuloRing 15 as F₁₇
open import Algebra.Bundles using (module CommutativeRing)
private R = F₁₇.commutativeRing
open CommutativeRing R using (_≈_; _*_; *-identityˡ)
open import Fourier.Duality R using (Signal; module LinearEquivalence)
open import Fourier.Two R using (K; _⊕_; convolution-theorem)
open import Fourier.Convolution R using (convolution)
open import Fourier.Inversion R using (transform)
open import Fourier.Repair.Binary R using (sign)
open import Fourier.Repair.TwoPoint R using (basis)
import Fourier.Repair.Windows R as W
import Fourier.Repair.BinaryRepair R as B
open import Fourier.Repair.Checks R using (take; skip; end)

pulse : Signal 2
pulse zero = 0
pulse (suc zero) = 1

digit : Fin 2 → Bool
digit zero = false
digit (suc zero) = true

pulse-spectrum : ∀ ν → transform K pulse ν ≈ sign (digit ν)
pulse-spectrum zero = E.refl
pulse-spectrum (suc zero) = E.refl

swap = convolution _⊕_ pulse
qs : Vec (Signal 2 → Signal 2) 3
qs = (λ x → x) ∷ (λ x → x) ∷ swap ∷ []
ks : Vec (Fin 2 → Bool) 3
ks = (λ _ → false) ∷ (λ _ → false) ∷ digit ∷ []

diagonal : ∀ j x ν → transform K (lookup qs j x) ν ≈ sign (lookup ks j ν) * transform K x ν
diagonal zero x ν = E.sym (*-identityˡ (transform K x ν))
diagonal (suc zero) x ν = E.sym (*-identityˡ (transform K x ν))
diagonal (suc (suc zero)) x zero = convolution-theorem pulse x zero
diagonal (suc (suc zero)) x (suc zero) = convolution-theorem pulse x (suc zero)

β : Fin 4 → Vec Bool 3
β = lookup ((false ∷ false ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ []) ∷
            (false ∷ true ∷ false ∷ []) ∷ (false ∷ true ∷ true ∷ []) ∷ [])

nodes : Vec ℕ 4
nodes = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []

module Batch = B.Product {s = 1} (basis 9 E.refl) 9 E.refl nodes β (+ 1) 1 qs ks

window : ∀ ν → Batch.Window ν
window zero = record { size = 1 ; rows = take (skip (skip (skip end))) ; budget = s≤s z≤n
  ; gaps = (λ ()) , lift tt ; inside = (0 , E.refl , z≤n) , (0 , E.refl , z≤n) , (1 , E.refl , s≤s z≤n) , tt }
window (suc zero) = record { size = 1 ; rows = skip (take (skip (skip end))) ; budget = s≤s z≤n
  ; gaps = (λ ()) , lift tt ; inside = (0 , E.refl , z≤n) , (1 , E.refl , s≤s z≤n) , (0 , E.refl , z≤n) , tt }
module Repair = Batch.With window

exact-swap : ∀ X i a → Repair.apply-all X i a ≈ swap (X i) a
exact-swap = Repair.correct diagonal

input : Fin 4 → Signal 2
input i = lookup (lookup ((1 ∷ 2 ∷ []) ∷ (3 ∷ 5 ∷ []) ∷ (7 ∷ 11 ∷ []) ∷ (13 ∷ 16 ∷ []) ∷ []) i)

demo : Vec (Vec ℕ 2) 4
demo = tabulate (λ i → tabulate (λ a → F₁₇.normalize (Repair.apply-all input i a)))

expected : Vec (Vec ℕ 2) 4
expected = (2 ∷ 1 ∷ []) ∷ (5 ∷ 3 ∷ []) ∷ (11 ∷ 7 ∷ []) ∷ (16 ∷ 13 ∷ []) ∷ []

demo-correct : demo E.≡ expected
demo-correct = VP.tabulate-cong {f = λ i → tabulate (λ a → F₁₇.normalize (Repair.apply-all input i a))} {g = λ i → tabulate (λ a → F₁₇.normalize (swap (input i) a))}
  (λ i → VP.tabulate-cong {f = λ a → F₁₇.normalize (Repair.apply-all input i a)} {g = λ a → F₁₇.normalize (swap (input i) a)} (exact-swap input i))

-- The automatic constructor computes the same budget from the bit labels.
module Computed = W.Automatic (basis 9 E.refl) 9 E.refl nodes β (+ 1) 1 qs ks

one-check : Computed.width E.≡ 1
one-check = E.refl
