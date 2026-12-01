{-# OPTIONS --safe --without-K #-}
-- A complete scalar-leaf transform over any commutative ring. All hypotheses
-- concern the concrete schedule constants; polynomial inputs are unrestricted.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import NTT.Radix2Index
module NTT.Radix2Product (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-law : ∀ x → CommutativeRing._≈_ R (nf x) x)
  (tw rev : ∀ {k} → Path k → CommutativeRing.Carrier R) where

open CommutativeRing R
import Data.Vec.Base as V
import Data.Fin.Base as F
import Relation.Binary.PropositionalEquality as E
import NTT.Radix2Layers R nf 1 tw rev as L
import NTT.Radix2Evaluation R nf nf-law 1 tw rev as EV
import NTT.Radix2Inverse R nf nf-law 1 tw rev as INV
import Polynomial.Negacyclic R nf nf-law as P
import Polynomial.Negacyclic R nf nf-law as VP
import Polynomial.Negacyclic R nf nf-law as C
import Order.Period *-monoid as Pow
open import NTT.VectorBlocks using (lookup-zip)
open Layout Carrier 1 using (pack-zip)

Poly : ℕ → Set
Poly h = V.Vec Carrier (width 1 h)

input : ∀ h → Poly h → L.State 0 h
input h a top = a

spectrum : ∀ h → Poly h → L.State (end 0 h) 0
spectrum h a = L.forward h (input h a)

opaque
  ntt : ∀ h → Poly h → Poly h
  ntt h a = L.pack h (spectrum h a) top

unpackDense : ∀ h → Poly h → L.State (end 0 h) 0
unpackDense h a = L.unpack h (input h a)

opaque
  invNTT : ∀ h → Carrier → Poly h → Poly h
  invNTT h f t = P.scale f (L.backward h (unpackDense h t) top)

times : Carrier → Carrier → Carrier
times a b = nf (a * b)

multiplyNTT : ∀ {n} → V.Vec Carrier n → V.Vec Carrier n → V.Vec Carrier n
multiplyNTT = V.zipWith times

product : ∀ h → Carrier → Poly h → Poly h → Poly h
product h f a b = invNTT h f (multiplyNTT (ntt h a) (ntt h b))

first : V.Vec Carrier 1 → Carrier
first v = V.lookup v F.zero

singleton-eval : ∀ (v : V.Vec Carrier 1) x → VP.eval v x ≈ first v
singleton-eval (a V.∷ V.[]) x = trans (+-cong refl (zeroʳ x)) (+-identityʳ a)

leaf-value : ∀ h → EV.RootSchedule 0 h → (a : Poly h) (u : Path (end 0 h)) →
  first (spectrum h a u) ≈ VP.eval a (L.factorValue u)
leaf-value h roots a u = trans (sym (singleton-eval (spectrum h a u) x))
  (EV.forward-eval h roots (input h a) (VP.eval a)
    (λ { top _ _ → refl }) u x (*-identityʳ x))
  where x = L.factorValue u

leaf-root : ∀ h → EV.RootSchedule 0 h → (u : Path (end 0 h)) →
  Pow._^_ (L.factorValue u) (width 1 h) ≈ (- 1#)
leaf-root h roots u = EV.leaf-law h roots (λ x → Pow._^_ x (width 1 h) ≈ (- 1#))
  (λ { top _ root → root }) u (L.factorValue u) (*-identityʳ (L.factorValue u))

-- Splitting the flat pointwise product retrieves the product of precisely
-- the same two leaf entries, including at the boundaries of every block.
opaque
  unfolding ntt
  unpack-times : ∀ h (a b : Poly h) (u : Path (end 0 h)) →
    unpackDense h (multiplyNTT (ntt h a) (ntt h b)) u E.≡
    multiplyNTT (spectrum h a u) (spectrum h b u)
  unpack-times h a b = L.unpack-of-blocks h
    (λ u → multiplyNTT (spectrum h a u) (spectrum h b u))
    (input h (multiplyNTT (ntt h a) (ntt h b)))
    (λ { top → E.sym (pack-zip h times (spectrum h a) (spectrum h b) top) })

spectrum-product : ∀ h → EV.RootSchedule 0 h → (a b : Poly h) →
  ∀ u i → V.lookup (unpackDense h (multiplyNTT (ntt h a) (ntt h b)) u) i ≈
          V.lookup (spectrum h (P.mul a b) u) i
spectrum-product h roots a b u F.zero
  rewrite unpack-times h a b u | lookup-zip times (spectrum h a u) (spectrum h b u) F.zero =
  trans (nf-law _) (trans (*-cong (leaf-value h roots a u) (leaf-value h roots b u))
   (trans (sym (C.negacyclic-mul-eval a b (L.factorValue u) (leaf-root h roots u)))
     (sym (leaf-value h roots (P.mul a b) u))))
spectrum-product h roots a b u (F.suc ())

opaque
  unfolding invNTT
  product-correct : ∀ h f → EV.RootSchedule 0 h → INV.InverseSchedule 0 h →
    f * INV.scale h ≈ 1# → (a b : Poly h) → P._≈ᵖ_ (product h f a b) (P.mul a b)
  product-correct h f roots inverse unit a b = INV.scaled-recover h f inverse unit
    (input h (P.mul a b)) (unpackDense h (multiplyNTT (ntt h a) (ntt h b)))
    (spectrum-product h roots a b) top

opaque
  unfolding ntt invNTT
  inverse-forward : ∀ h f → INV.InverseSchedule 0 h → f * INV.scale h ≈ 1# →
    (a : Poly h) → P._≈ᵖ_ (invNTT h f (ntt h a)) a
  inverse-forward h f inv unit a = INV.scaled-recover h f inv unit (input h a)
    (unpackDense h (ntt h a)) (λ p i → from-eq (E.cong (λ v → V.lookup v i)
      (L.unpack-of-blocks h (spectrum h a) (input h (ntt h a)) (λ { top → E.refl }) p))) top
    where
    from-eq : ∀ {a b : Carrier} → a E.≡ b → a ≈ b
    from-eq E.refl = refl

import NTT.Radix2Address as Addr

opaque
  unfolding ntt
  dense-evaluation : ∀ h → EV.RootSchedule 0 h → (a : Poly h) (i : F.Fin (width 1 h)) →
    V.lookup (ntt h a) i ≈ VP.eval a (L.factorValue (Addr.pathAt h top i))
  dense-evaluation h roots a i =
    E.subst (λ v → v ≈ VP.eval a (L.factorValue (Addr.pathAt h top i)))
      (E.sym (Addr.pack-at h (spectrum h a) top i))
      (leaf-value h roots a (Addr.pathAt h top i))
