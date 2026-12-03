{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Fourier.Repair.Binary (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc; _≤_)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Bool.Base using (Bool; false; true; _xor_)
open import Data.Vec.Base using (Vec; []; _∷_; map; zipWith; lookup)
open import Data.Fin.Base as F using (Fin)
open import Fourier.Repair.Prediction R
open import Fourier.Duality R using (Signal; LinearEquivalence; module LinearEquivalence; module Linear)
open import Order.Period *-monoid using (_^_)
import Algebra.Properties.Monoid.Mult *-monoid as Power
import Algebra.Properties.Ring ring as Ring
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M
import Algebra.Properties.AbelianGroup +-abelianGroup as G
import Relation.Binary.PropositionalEquality as E
import Fourier.Diagonal R as D
open import Polynomial.Vector semiring using () renaming (eval to evalᵛ)

sign : Bool → Carrier
sign false = 1#
sign true = - 1#

square-sign : ∀ b → sign b * sign b ≈ 1#
square-sign false = *-identityˡ _
square-sign true = trans (Ring.-1*x≈-x _) (Ring.-‿involutive _)

sign-xor : ∀ b c → sign b * sign c ≈ sign (b xor c)
sign-xor false c = *-identityˡ _
sign-xor true false = *-identityʳ _
sign-xor true true = square-sign true

phase : ∀ {m} → Vec Bool m → Carrier
phase [] = 1#
phase (b ∷ bs) = sign b * phase bs

phase-weight : ∀ {m} (bs : Vec Bool m) → phase bs ≈ (- 1#) ^ count bs
phase-weight [] = refl
phase-weight (false ∷ bs) = trans (*-identityˡ _) (phase-weight bs)
phase-weight (true ∷ bs) = *-cong refl (phase-weight bs)

unshift : ∀ {m} (β k : Vec Bool m) → phase β * phase (zipWith _xor_ β k) ≈ phase k
unshift [] [] = *-identityˡ _
unshift (b ∷ β) (c ∷ k) = trans (M.medial _ _ _ _) (*-cong local (unshift β k))
  where
  local : sign b * sign (b xor c) ≈ sign c
  local = trans (*-cong refl (sym (sign-xor b c))) (trans (sym (*-assoc _ _ _))
    (trans (*-cong (square-sign b) refl) (*-identityˡ _)))

negative-two = (- 1#) + (- 1#)
one-minus-two : 1# + negative-two ≈ - 1#
one-minus-two = trans (sym (+-assoc _ _ _)) (trans (+-cong (-‿inverseʳ _) refl) (+-identityˡ _))

start-sign : ℤ → Carrier
start-sign (+ a) = (- 1#) ^ a
start-sign -[1+ a ] = (- 1#) ^ suc a

private
  square-power : ∀ n → ((- 1#) ^ n) * ((- 1#) ^ n) ≈ 1#
  square-power zero = *-identityˡ _
  square-power (suc n) = trans (M.medial _ _ _ _) (trans (*-cong (square-sign true) (square-power n)) (*-identityˡ _))

  shift-sign : ∀ u c k → Offset u c k → start-sign u * ((- 1#) ^ k) ≈ (- 1#) ^ c
  shift-sign (+ a) .(k N.+ a) k E.refl = trans (*-comm _ _) (sym (Power.×-homo-+ (- 1#) k a))
  shift-sign -[1+ a ] c .(c N.+ suc a) E.refl = trans (*-cong refl (Power.×-homo-+ (- 1#) c (suc a)))
    (trans (M.x∙yz≈y∙xz _ _ _) (trans (*-cong refl (square-power (suc a))) (*-identityʳ _)))

predict : ∀ {m} (β k : Vec Bool m) → ℤ → ℕ → Carrier
predict {m} β k lo d = phase β * (start-sign lo *
  eval (polynomial m d negative-two (shift-start lo)) (map bit (zipWith _xor_ β k)))

predict-correct : ∀ {m} (β k : Vec Bool m) lo d offset →
  Offset lo (count (zipWith _xor_ β k)) offset → offset ≤ d → predict β k lo d ≈ phase k
predict-correct β k lo d off pos le = trans (*-cong refl
  (trans (*-cong refl (trans (predict-window bs lo d off negative-two pos le) (Power.×-congʳ off one-minus-two)))
    (trans (shift-sign lo (count bs) off pos) (sym (phase-weight bs))))) (unshift β k)
  where bs = zipWith _xor_ β k

-- Query sign q exposes its binary digit as (1-q)/2. Apply the same
-- formula after multiplying by the sign of the row shift.
indicator : ∀ half → half * (1# + 1#) ≈ 1# → ∀ b c →
  half * (1# - sign b * sign c) ≈ bit (b xor c)
indicator half unit b c = trans (*-cong refl (+-cong refl (-‿cong (sign-xor b c)))) (by-digit (b xor c))
  where
  by-digit : ∀ d → half * (1# - sign d) ≈ bit d
  by-digit false = trans (*-cong refl (-‿inverseʳ _)) (zeroʳ _)
  by-digit true = trans (*-cong refl (+-cong refl (Ring.-‿involutive _))) unit

-- Evaluate the degree-indexed polynomial on ordinary signals. Each query
-- has the given sign action in the common basis. No basis conversion occurs
-- in this evaluator.
module Queries {n} (basis : LinearEquivalence n) (half : Carrier) (unit : half * (1# + 1#) ≈ 1#) where
  open LinearEquivalence basis
  open Linear to-linear using (adds; scales; respects)
  Op = Signal n → Signal n

  -- The selector (1 - sign b·Q)/2 as the polynomial half - half·sign b·X at Q.
  variable-op : Bool → Op → Op
  variable-op b = D.apply (half ∷ half * (- sign b) ∷ [])

  private
    action : ∀ Q (k : Fin n → Bool) → (∀ x ν → to (Q x) ν ≈ sign (k ν) * to x ν) →
      ∀ b x ν → to (variable-op b Q x) ν ≈ bit (b xor k ν) * to x ν
    action Q k diag b x ν =
      trans (D.diagonal-eval to-linear diag p x ν) (*-cong (value (k ν)) refl)
      where
      p = half ∷ half * (- sign b) ∷ []
      value : ∀ d → evalᵛ p (sign d) ≈ bit (b xor d)
      value d = trans (+-cong refl (trans (*-cong refl (trans (+-cong refl (zeroʳ _)) (+-identityʳ _)))
        (trans (M.x∙yz≈y∙xz (sign d) half _) (*-cong refl (trans (sym (Ring.-‿distribʳ-* _ _))
          (-‿cong (*-comm _ _)))))))
        (trans (+-cong (sym (*-identityʳ half)) refl) (trans (sym (distribˡ half 1# _))
          (indicator half unit b d)))

  apply : ∀ {m d} → Form m d → Vec Bool m → Vec Op m → Op
  apply (con a) [] [] x i = a * x i
  apply (skip p) (b ∷ bs) (q ∷ qs) = apply p bs qs
  apply (affine p t r) (b ∷ bs) (q ∷ qs) x i =
    apply p bs qs x i + t * variable-op b q (apply r bs qs x) i

  values : ∀ {m} → Vec (Fin n → Bool) m → Fin n → Vec Bool m
  values [] ν = []
  values (k ∷ ks) ν = k ν ∷ values ks ν

  apply-law : ∀ {m d} (p : Form m d) β (qs : Vec Op m) (ks : Vec (Fin n → Bool) m) →
    (∀ j x ν → to (lookup qs j x) ν ≈ sign (lookup ks j ν) * to x ν) →
    ∀ x ν → to (apply p β qs x) ν ≈ eval p (map bit (zipWith _xor_ β (values ks ν))) * to x ν
  apply-law (con a) [] [] [] diag x ν = scales a x ν
  apply-law (skip p) (b ∷ bs) (q ∷ qs) (k ∷ ks) diag x ν = apply-law p bs qs ks
    (λ j → diag (F.suc j)) x ν
  apply-law (affine p t r) (b ∷ bs) (q ∷ qs) (k ∷ ks) diag x ν = trans (adds _ _ ν)
    (trans (+-cong (apply-law p bs qs ks tail-law x ν) (trans (scales t _ ν)
      (trans (*-cong refl (trans (action q k (diag F.zero) b (apply r bs qs x) ν)
        (*-cong refl (apply-law r bs qs ks tail-law x ν))))
        (trans (M.x∙yz≈y∙xz t _ _) (trans (*-cong refl (sym (*-assoc t _ _))) (sym (*-assoc _ _ _)))))))
      (sym (distribʳ _ _ _)))
    where
    tail-law = λ j → diag (F.suc j)

  predictor : ∀ {m} (β : Vec Bool m) → ℤ → ℕ → Vec Op m → Op
  predictor {m} β lo d qs x i = phase β * (start-sign lo * apply (polynomial m d negative-two (shift-start lo)) β qs x i)

  diagonal : ∀ {m} (β : Vec Bool m) lo d qs ks →
    (∀ j x ν → to (lookup qs j x) ν ≈ sign (lookup ks j ν) * to x ν) →
    ∀ x ν → to (predictor β lo d qs x) ν ≈ predict β (values ks ν) lo d * to x ν
  diagonal {m} β lo d qs ks diag x ν = trans (scales (phase β) _ ν)
    (trans (*-cong refl (trans (scales (start-sign lo) _ ν)
      (trans (*-cong refl (apply-law (polynomial m d negative-two (shift-start lo)) β qs ks diag x ν))
        (sym (*-assoc _ _ _))))) (sym (*-assoc _ _ _)))
