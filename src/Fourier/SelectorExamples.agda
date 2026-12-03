{-# OPTIONS --safe --without-K #-}
-- Spectral selectors over F₁₇ for an operator with eigenvalues 1, -1, 0,
-- as for σ = E₊ - E₋ in Algebra.Selectors. Newton interpolation of the
-- indicator of the eigenvalue 1 gives (s² + s)/2 = 9s + 9s², and the
-- selector keeps exactly the coordinates with eigenvalue 1.
module Fourier.SelectorExamples where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
import Relation.Binary.PropositionalEquality as E
import Modular.Ring 15 as R
open import Modular.Base using (normalize)
open import Fourier.Duality R.commutativeRing using (Linear)
import Fourier.Diagonal R.commutativeRing as D
open import Polynomial.Newton R.commutativeRing using (Units)

-- Eigenvalues 1, -1 = 16 and 0.
nodes : Vec ℕ 3
nodes = 1 ∷ 16 ∷ 0 ∷ []

-- Inverses of 16 - 1, 0 - 1 and 0 - 16 modulo 17.
units : Units nodes
units = (λ { F.zero → 8 , E.refl ; (F.suc F.zero) → 16 , E.refl })
      , (λ { F.zero → 1 , E.refl })
      , (λ ())
      , tt

-- σ on four coordinates: eigenvalue index of each coordinate.
class : Fin 4 → Fin 3
class = V.lookup (F.zero ∷ F.suc F.zero ∷ F.suc (F.suc F.zero) ∷ F.zero ∷ [])

σ : D.Op 4
σ x i = V.lookup nodes (class i) ℕ.* x i

identity : Linear {4} (λ x → x)
identity = record { respects = λ f g h → h ; adds = λ f g i → E.refl ; scales = λ c f i → E.refl }

module S = D.Select identity nodes units {σ} class (λ x ν → E.refl)

plus : Fin 3 → ℕ
plus F.zero = 1
plus _ = 0

selector-plus : V.map (normalize 15) (S.selector plus) E.≡ 0 ∷ 9 ∷ 9 ∷ []
selector-plus = E.refl

-- Applied to the constant signal 5, the selector keeps coordinates 0 and 3.
kept : V.tabulate (λ i → normalize 15 (D.apply (S.selector plus) σ (λ _ → 5) i)) E.≡ 5 ∷ 0 ∷ 0 ∷ 5 ∷ []
kept = E.refl
