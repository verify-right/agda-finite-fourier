{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.DoubleScale (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where
open CommutativeRing R
open import Agda.Builtin.Nat using (Nat; zero; suc)
import Data.Vec.Base as V
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality using (_≡_; cong) renaming (refl to ≡refl)
double : Carrier → Carrier
double x = nf (x + x)
powerTwo : Nat → Carrier
powerTwo zero = 1#
powerTwo (suc n) = (1# + 1#) * powerTwo n
iterateDouble : Nat → Carrier → Carrier
iterateDouble zero x = x
iterateDouble (suc n) x = iterateDouble n (double x)
power-double : ∀ p → p + p ≈ (1# + 1#) * p
power-double p = sym (trans (distribʳ p 1# 1#) (+-cong (*-identityˡ p) (*-identityˡ p)))
iterate-as-scale : ∀ n x → iterateDouble n x ≈ powerTwo n * x
iterate-as-scale zero x = sym (*-identityˡ x)
iterate-as-scale (suc n) x = trans (iterate-as-scale n (double x))
  (trans (*-cong refl (nf-correct (x + x)))
  (trans (distribˡ (powerTwo n) x x)
  (trans (sym (distribʳ x (powerTwo n) (powerTwo n)))
    (*-cong (power-double (powerTwo n)) refl))))
cancel-double : ∀ n s → s * powerTwo n ≈ 1# → ∀ x → nf (s * iterateDouble n x) ≈ x
cancel-double n s inverse x = trans (nf-correct (s * iterateDouble n x))
  (trans (*-cong refl (iterate-as-scale n x))
  (trans (sym (*-assoc s (powerTwo n) x))
  (trans (*-cong inverse refl) (*-identityˡ x))))
iterateVector : ∀ {m} → Nat → V.Vec Carrier m → V.Vec Carrier m
iterateVector zero xs = xs
iterateVector (suc n) xs = iterateVector n (V.map double xs)
lookup-map : ∀ {A B : Set} {m} (f : A → B) (xs : V.Vec A m) (i : Fin.Fin m) →
  V.lookup (V.map f xs) i ≡ f (V.lookup xs i)
lookup-map f (x V.∷ xs) Fin.zero = ≡refl
lookup-map f (x V.∷ xs) (Fin.suc i) = lookup-map f xs i
lookup-iterate : ∀ {m} n (xs : V.Vec Carrier m) (i : Fin.Fin m) →
  V.lookup (iterateVector n xs) i ≡ iterateDouble n (V.lookup xs i)
lookup-iterate zero xs i = ≡refl
lookup-iterate (suc n) xs i rewrite lookup-iterate n (V.map double xs) i | lookup-map double xs i = ≡refl
vector-cancel : ∀ {m} n s → s * powerTwo n ≈ 1# → (xs : V.Vec Carrier m) (i : Fin.Fin m) →
  V.lookup (V.map (λ x → nf (s * x)) (iterateVector n xs)) i ≈ V.lookup xs i
vector-cancel n s inverse xs i
  rewrite lookup-map (λ x → nf (s * x)) (iterateVector n xs) i | lookup-iterate n xs i =
  cancel-double n s inverse (V.lookup xs i)
