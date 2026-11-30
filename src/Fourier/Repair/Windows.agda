{-# OPTIONS --safe --without-K #-}
-- Ported from Quest 30, Spectral/Windows.agda.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ; lift)
module Fourier.Repair.Windows (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc; _∸_; _⊔_; _≤_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Bool.Base using (Bool; _xor_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as E
open import Fourier.Duality R using (Signal; LinearEquivalence)
open import Fourier.Repair.Prediction R using (Offset; count)
open import Fourier.Repair.Checks R using (Selection; end; take; skip; Off; embed; selected; at-selected)
import Polynomial.Newton R as Newton
import Fourier.Repair.Binary R as Binary
import Fourier.Repair.BinaryRepair R as B

InWindow : ℤ → ℕ → ℕ → Set
InWindow lo d c = Σ ℕ (λ h → Offset lo c h × (h ≤ d))

inside? : ∀ lo d c → Dec (InWindow lo d c)
inside? (+ a) d c with a NP.≤? c | (c ∸ a) NP.≤? d
... | yes lb | yes ub = yes ((c ∸ a) , E.sym (NP.m∸n+n≡m lb) , ub)
... | no low | _ = no λ { (h , eq , _) → low (E.subst (a ≤_) (E.sym eq) (NP.m≤n+m a h)) }
... | yes _ | no high = no λ { (h , eq , ub) → high (E.subst (_≤ d)
  (E.sym (E.trans (E.cong (_∸ a) eq) (NP.m+n∸n≡m h a))) ub) }
inside? -[1+ a ] d c with (c N.+ suc a) NP.≤? d
... | yes ub = yes ((c N.+ suc a) , E.refl , ub)
... | no high = no λ { (_ , E.refl , ub) → high ub }

private
  mask : ∀ {w} (P : Fin w → Set) → (∀ i → Dec (P i)) → Σ ℕ (λ j → Σ (Selection j w) (λ q → Off q P))
  mask {0} P test = 0 , end , tt
  mask {suc w} P test with test F.zero | mask (λ i → P (F.suc i)) (λ i → test (F.suc i))
  ... | yes ok | j , q , rest = j , skip q , ok , rest
  ... | no _   | j , q , rest = suc j , take q , rest

  worst : ∀ n → (Fin n → ℕ) → ℕ
  worst zero f = 0
  worst (suc n) f = f F.zero ⊔ worst n (λ j → f (F.suc j))

  bounded : ∀ {n} (f : Fin n → ℕ) i → f i ≤ worst n f
  bounded {suc _} f F.zero = NP.m≤m⊔n _ _
  bounded {suc _} f (F.suc i) = NP.≤-trans (bounded (λ j → f (F.suc j)) i) (NP.m≤n⊔m _ _)

restrict-units : ∀ {j w} (q : Selection j w) (xs : Vec Carrier w) → Newton.Units xs → Newton.Units (selected q xs)
restrict-units end [] units = lift tt
restrict-units (skip q) (x ∷ xs) (gap , rest) = restrict-units q xs rest
restrict-units (take q) (x ∷ xs) (gap , rest) = (λ i →
  E.subst (λ v → Σ Carrier (λ t → (v - x) * t ≈ 1#)) (E.sym (at-selected q xs i)) (gap (embed q i))) , restrict-units q xs rest

module Automatic {n w m} (basis : LinearEquivalence n) (half : Carrier) (unit : half * (1# + 1#) ≈ 1#)
  (nodes : Vec Carrier w) (β : Fin w → Vec Bool m) (lo : ℤ) (d : ℕ)
  (qs : Vec (Signal n → Signal n) m) (ks : Vec (Fin n → Bool) m) where
  module Q = Binary.Queries basis half unit
  private
    weight = λ ν i → count (zipWith _xor_ (β i) (Q.values ks ν))
    partition = λ ν → mask (λ i → InWindow lo d (weight ν i)) (λ i → inside? lo d (weight ν i))
  misses = λ ν → proj₁ (partition ν)
  width = worst n misses
  module Product = B.Product {s = width} basis half unit nodes β lo d qs ks
  window : Newton.Units nodes → ∀ ν → Product.Window ν
  window units ν = record { size = misses ν ; rows = q ; budget = bounded misses ν
    ; gaps = restrict-units q nodes units ; inside = proj₂ (proj₂ (partition ν)) }
    where q = proj₁ (proj₂ (partition ν))
  module Run (units : Newton.Units nodes) = Product.With (window units)
