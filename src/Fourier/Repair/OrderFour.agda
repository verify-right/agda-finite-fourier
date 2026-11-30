{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/OrderFour.agda.
module Fourier.Repair.OrderFour where

open import Data.Nat.Base using (ℕ; z≤n; s≤s)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Level using (lift)
import Relation.Binary.PropositionalEquality as E
import Algebra.ModuloRing 15 as F₁₇
open import Algebra.Bundles using (module CommutativeRing)
private R = F₁₇.commutativeRing
open CommutativeRing R using (_*_; _+_; _-_)
open import Fourier.Repair.Checks R using (take; skip; end)
import Fourier.Repair.Local R as L
import Fourier.Vandermonde R as VDM
import Fourier.Hermite R as H
import Fourier.Repair.Checks R as C

-- At order four both exceptional rows disagree. Two checks determine their
-- amplitudes, even though the first evaluation node is zero.
sites : Vec ℕ 3
sites = 0 ∷ 4 ∷ 8 ∷ []
p : Fin 3 → ℕ
p = lookup (3 ∷ 5 ∷ 4 ∷ [])
x : Fin 3 → ℕ
x = lookup (3 ∷ 5 ∷ 2 ∷ [])
module At = L.At {s = 2} sites
bad : At.Exceptions
bad = record { count = 2 ; rows = take (take (skip end)) ; fits = s≤s (s≤s z≤n)
  ; units = (λ { zero → 13 , E.refl }) , (λ ()) , lift tt }
module T = At.With 4 13 p 4 bad

hp hx : Fin 2 → ℕ
hp h = VDM.check sites (λ i → p i * x i) (Data.Fin.Base.toℕ h)
hx h = VDM.check sites x (Data.Fin.Base.toℕ h)
coefficients = T.first hp hx
output : Fin 3 → ℕ
output i = (H.filter 4 13 (p i) * x i - p i * v) + 4 * v
  where v = C.lift sites coefficients i

demo₄ : Vec ℕ 3
demo₄ = tabulate (λ i → F₁₇.normalize (output i))
example₄ : demo₄ E.≡ (12 ∷ 3 ∷ 8 ∷ [])
example₄ = E.refl
