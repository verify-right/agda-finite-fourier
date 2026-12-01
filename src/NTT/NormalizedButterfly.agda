{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module NTT.NormalizedButterfly (R : CommutativeRing 0ℓ 0ℓ)
  (nf : CommutativeRing.Carrier R → CommutativeRing.Carrier R)
  (nf-correct : ∀ x → CommutativeRing._≈_ R (nf x) x) where
open CommutativeRing R
open import NTT.QuadraticPair using (Pair; pair)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
import Data.Vec.Base as V
import NTT.Butterfly R as B

forward : Carrier → Pair Carrier → Pair Carrier
forward z (pair a b) = pair (nf (a + z * b)) (nf (a + (- (z * b))))
inverse : Carrier → Pair Carrier → Pair Carrier
inverse z (pair a b) = pair (nf (a + b)) (nf (z * (b + (- a))))

two : Pair Carrier → Pair Carrier
two (pair a b) = pair (a + a) (b + b)

transPair : ∀ {x y z} → B._≈pair_ x y → B._≈pair_ y z → B._≈pair_ x z
transPair (a , b) (c , d) = trans a c , trans b d
forward-correct : ∀ z p → B._≈pair_ (forward z p) (B.forward z p)
forward-correct z (pair a b) = nf-correct _ , nf-correct _
inverse-correct : ∀ z p → B._≈pair_ (inverse z p) (B.inverseUnscaled z p)
inverse-correct z (pair a b) = nf-correct _ , nf-correct _
inverse-cong : ∀ z {p q} → B._≈pair_ p q → B._≈pair_ (B.inverseUnscaled z p) (B.inverseUnscaled z q)
inverse-cong z (a , b) = +-cong a b , *-cong refl (+-cong b (-‿cong a))

normalized-roundtrip : ∀ z zi a b → zi * z ≈ (- 1#) →
  B._≈pair_ (inverse zi (forward z (pair a b))) (two (pair a b))
normalized-roundtrip z zi a b inv =
  transPair (inverse-correct zi (forward z (pair a b)))
    (transPair (inverse-cong zi (forward-correct z (pair a b)))
      (B.butterfly-roundtrip z zi a b inv))

-- Each list position may have a different twiddle. InversePairs records the
-- precise algebraic condition without assuming a field or a primitive root.
InversePairs : ∀ {n} → V.Vec Carrier n → V.Vec Carrier n → Set
InversePairs V.[] V.[] = ⊤
InversePairs (z V.∷ zs) (zi V.∷ zis) = (zi * z ≈ (- 1#)) × InversePairs zs zis
infix 4 _≈pairs_
_≈pairs_ : ∀ {n} → V.Vec (Pair Carrier) n → V.Vec (Pair Carrier) n → Set
V.[] ≈pairs V.[] = ⊤
(p V.∷ ps) ≈pairs (q V.∷ qs) = B._≈pair_ p q × (ps ≈pairs qs)

forwardParallel : ∀ {n} → V.Vec Carrier n → V.Vec (Pair Carrier) n → V.Vec (Pair Carrier) n
forwardParallel = V.zipWith forward
inverseParallel : ∀ {n} → V.Vec Carrier n → V.Vec (Pair Carrier) n → V.Vec (Pair Carrier) n
inverseParallel = V.zipWith inverse

parallel-roundtrip : ∀ {n} (zs zis : V.Vec Carrier n) (xs : V.Vec (Pair Carrier) n) →
  InversePairs zs zis → inverseParallel zis (forwardParallel zs xs) ≈pairs V.map two xs
parallel-roundtrip V.[] V.[] V.[] tt = tt
parallel-roundtrip (z V.∷ zs) (zi V.∷ zis) (pair a b V.∷ xs) (inv , invs) =
  normalized-roundtrip z zi a b inv , parallel-roundtrip zs zis xs invs
