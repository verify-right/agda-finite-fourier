{-# OPTIONS --safe --without-K #-}
-- Coefficient-pair Horner residues agree with ordinary polynomial evaluation
-- at the quadratic generator. All dimensions and coefficients are arbitrary.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticHorner (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R))
  (w : CommutativeRing.Carrier R)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where
open CommutativeRing R
open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_*_ to _*ℕ_)
open import Data.Product using (_,_; proj₁; proj₂)
open import NTT.QuadraticPair using (pair)
import Data.Vec.Base as V
import NTT.QuadraticRing R _≈?_ w as Q
import NTT.DensePolynomial Q.commutativeRingQ as P
import Algebra.Solver.Ring.NaturalCoefficients.Default as Solver
module S = Solver commutativeSemiring
open S using (solve; _:=_; _:+_; _:*_; con)

base : Carrier → Q.K
base a = pair a 0#
u : Q.K
u = pair 0# 1#
residue : ∀ {n} → V.Vec Carrier (n *ℕ 2) → Q.K
residue {zero} V.[] = Q.zeroQ
residue {suc n} (a V.∷ b V.∷ rest) with residue {n = n} rest
... | pair r s = pair (nf (a + w * r)) (nf (b + w * s))

toPoly : ∀ {n} → V.Vec Carrier (n *ℕ 2) → P.Poly (n *ℕ 2)
toPoly {zero} V.[] = P.con Q.zeroQ
toPoly {suc n} (a V.∷ b V.∷ rest) = base a P.▹ base b P.▹ toPoly {n = n} rest

q-sym : ∀ {a b} → Q._≈Q_ a b → Q._≈Q_ b a
q-sym h = sym (proj₁ h) , sym (proj₂ h)

half-step : ∀ a b r s →
  Q._≈Q_ (Q._+Q_ (base a) (Q._*Q_ u (Q._+Q_ (base b) (Q._*Q_ u (pair r s)))))
          (pair (a + w * r) (b + w * s))
half-step a b r s =
  solve 5 (λ w a b r s →
    (a :+ (con 0 :* (b :+ ((con 0 :* r) :+ w :* (con 1 :* s))) :+
      w :* (con 1 :* (con 0 :+ ((con 0 :* s) :+ (con 1 :* r)))))) :=
    (a :+ w :* r)) refl w a b r s ,
  solve 5 (λ w a b r s →
    (con 0 :+ (con 0 :* (con 0 :+ ((con 0 :* s) :+ (con 1 :* r))) :+
      con 1 :* (b :+ ((con 0 :* r) :+ w :* (con 1 :* s))))) :=
    (b :+ w :* s)) refl w a b r s

residue-eval : ∀ {n} (xs : V.Vec Carrier (n *ℕ 2)) → Q._≈Q_ (residue {n = n} xs) (P.eval (toPoly {n = n} xs) u)
residue-eval {zero} V.[] = refl , refl
residue-eval {suc n} (a V.∷ b V.∷ rest) with residue {n = n} rest | residue-eval {n = n} rest
... | pair r s | ih = Q.transQ (nf-correct (a + w * r) , nf-correct (b + w * s))
  (Q.transQ (q-sym (half-step a b r s))
    (Q.add-cong (refl , refl) (Q.mul-cong (refl , refl)
      (Q.add-cong (refl , refl) (Q.mul-cong (refl , refl) ih)))))
