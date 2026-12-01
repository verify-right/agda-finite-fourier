{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticRing (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R)) (w : CommutativeRing.Carrier R) where

open CommutativeRing R
open import NTT.QuadraticPair public
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (yes; no)
import Algebra.Solver.Ring.AlmostCommutativeRing as ACR
import Algebra.Solver.Ring.NaturalCoefficients.Default as Solver
module S = Solver commutativeSemiring
open S using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Relation.Binary.PropositionalEquality using () renaming (refl to erefl)

K = Pair Carrier
infix 4 _≈Q_
_≈Q_ : K → K → Set
pair a b ≈Q pair c d = (a ≈ c) × (b ≈ d)

_≈Q?_ : Decidable _≈Q_
pair a b ≈Q? pair c d with a ≈? c | b ≈? d
... | yes ac | yes bd = yes (ac , bd)
... | no ne | _ = no (λ h → ne (proj₁ h))
... | _ | no ne = no (λ h → ne (proj₂ h))

_+Q_ = addQ _+_
_*Q_ = mulQ _+_ _*_ w
neg = negQ (-_)
zeroQ = pair 0# 0#
oneQ = pair 1# 0#

add-cong : ∀ {a b c d} → a ≈Q b → c ≈Q d → (a +Q c) ≈Q (b +Q d)
add-cong (a , b) (c , d) = +-cong a c , +-cong b d
neg-cong : ∀ {a b} → a ≈Q b → neg a ≈Q neg b
neg-cong (a , b) = -‿cong a , -‿cong b
mul-cong : ∀ {a b c d} → a ≈Q b → c ≈Q d → (a *Q c) ≈Q (b *Q d)
mul-cong (a , b) (c , d) = +-cong (*-cong a c) (*-cong refl (*-cong b d)) , +-cong (*-cong a d) (*-cong b c)

mul-assoc : ∀ x y z → ((x *Q y) *Q z) ≈Q (x *Q (y *Q z))
mul-assoc (pair a b) (pair c d) (pair e f) =
  solve 7 (λ w a b c d e f →
    ((a :* c :+ w :* (b :* d)) :* e :+ w :* ((a :* d :+ b :* c) :* f)) :=
    (a :* (c :* e :+ w :* (d :* f)) :+ w :* (b :* (c :* f :+ d :* e)))) refl w a b c d e f ,
  solve 7 (λ w a b c d e f →
    ((a :* c :+ w :* (b :* d)) :* f :+ (a :* d :+ b :* c) :* e) :=
    (a :* (c :* f :+ d :* e) :+ b :* (c :* e :+ w :* (d :* f)))) refl w a b c d e f

mul-comm : ∀ x y → (x *Q y) ≈Q (y *Q x)
mul-comm (pair a b) (pair c d) =
  +-cong (*-comm a c) (*-cong refl (*-comm b d)) ,
  trans (+-cong (*-comm a d) (*-comm b c)) (+-comm (d * a) (c * b))

mul-id : ∀ x → (oneQ *Q x) ≈Q x
mul-id (pair a b) =
  trans (+-cong (*-identityˡ a) (trans (*-cong refl (zeroˡ b)) (zeroʳ w))) (+-identityʳ a) ,
  trans (+-cong (*-identityˡ b) (zeroˡ a)) (+-identityʳ b)

distribQ : ∀ x y z → (x *Q (y +Q z)) ≈Q ((x *Q y) +Q (x *Q z))
distribQ (pair a b) (pair c d) (pair e f) =
  solve 7 (λ w a b c d e f → (a :* (c :+ e) :+ w :* (b :* (d :+ f))) :=
    ((a :* c :+ w :* (b :* d)) :+ (a :* e :+ w :* (b :* f)))) refl w a b c d e f ,
  solve 7 (λ w a b c d e f → (a :* (d :+ f) :+ b :* (c :+ e)) :=
    ((a :* d :+ b :* c) :+ (a :* f :+ b :* e))) refl w a b c d e f

transQ : ∀ {a b c} → a ≈Q b → b ≈Q c → a ≈Q c
transQ (a , b) (c , d) = trans a c , trans b d

commutativeRingQ : CommutativeRing 0ℓ 0ℓ
commutativeRingQ = record
  { Carrier = K ; _≈_ = _≈Q_ ; _+_ = _+Q_ ; _*_ = _*Q_ ; -_ = neg ; 0# = zeroQ ; 1# = oneQ
  ; isCommutativeRing = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record
                { isEquivalence = record { refl = refl , refl ; sym = λ h → sym (proj₁ h) , sym (proj₂ h) ; trans = transQ }
                ; ∙-cong = add-cong }
              ; assoc = λ x y z → +-assoc (real x) (real y) (real z) , +-assoc (imag x) (imag y) (imag z) }
            ; identity = (λ x → +-identityˡ (real x) , +-identityˡ (imag x)) , (λ x → +-identityʳ (real x) , +-identityʳ (imag x)) }
          ; inverse = (λ x → -‿inverseˡ (real x) , -‿inverseˡ (imag x)) , (λ x → -‿inverseʳ (real x) , -‿inverseʳ (imag x))
          ; ⁻¹-cong = neg-cong }
        ; comm = λ x y → +-comm (real x) (real y) , +-comm (imag x) (imag y) }
      ; *-cong = mul-cong ; *-assoc = mul-assoc
      ; *-identity = mul-id , (λ x → transQ (mul-comm x oneQ) (mul-id x))
      ; distrib = distribQ , (λ x y z → transQ (mul-comm (y +Q z) x)
        (transQ (distribQ x y z) (add-cong (mul-comm x y) (mul-comm x z)))) }
    ; *-comm = mul-comm } }
