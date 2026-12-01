{-# OPTIONS --safe --without-K #-}
-- Equivalence operations for the sealed, ordinary quadratic equality.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module NTT.QuadraticOpaqueEquivalence (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R)) (w : CommutativeRing.Carrier R) where
import NTT.QuadraticRing R _≈?_ w as Q
module QR = CommutativeRing Q.commutativeRingQ
import NTT.QuadraticOpaque R _≈?_ w as O

sym : ∀ {a b} → O._≈o_ a b → O._≈o_ b a
sym {a} {b} h = O.pack {a = b} {b = a} (QR.sym {x = a} {y = b} (O.unpack {a = a} {b = b} h))

trans : ∀ {a b c} → O._≈o_ a b → O._≈o_ b c → O._≈o_ a c
trans {a} {b} {c} h k = O.pack {a = a} {b = c}
  (Q.transQ {a = a} {b = b} {c = c} (O.unpack {a = a} {b = b} h) (O.unpack {a = b} {b = c} k))
