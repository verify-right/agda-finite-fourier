{-# OPTIONS --safe --without-K #-}
module Fourier.BitReverse256 where
import Data.Fin.Base as I
import Data.Fin.Properties as IP
import Data.Fin.Permutation as Perm
import Data.Nat.Base as N
import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as E
open import Relation.Nullary.Decidable using (from-yes)
open import NTT.BitReversal using (reverseBits)

rev : I.Fin 256 → N.ℕ
rev i = reverseBits 8 (I.toℕ i)
abstract
  bounded : ∀ i → rev i N.< 256
  bounded = from-yes (IP.all? (λ i → rev i NP.<? 256))

index : I.Fin 256 → I.Fin 256
index i = I.fromℕ< (bounded i)
number : ∀ i → I.toℕ (index i) E.≡ rev i
number i = IP.toℕ-fromℕ< (bounded i)

-- Use a transparent modular reduction for the finite involution certificate.
import Fourier.CyclicGroup 255 as C
revMod : I.Fin 256 → I.Fin 256
revMod i = C.wrap (rev i)
mod-index : ∀ i → revMod i E.≡ index i
mod-index i = IP.toℕ-injective (E.trans (C.repr (rev i)) (E.trans
  (Data.Nat.DivMod.m<n⇒m%n≡m (bounded i)) (E.sym (number i))))
  where import Data.Nat.DivMod
abstract
  twice : ∀ i → revMod (revMod i) E.≡ i
  twice = from-yes (IP.all? (λ i → revMod (revMod i) IP.≟ i))

bit-reversal : Perm.Permutation 256 256
bit-reversal = Perm.permutation revMod revMod twice twice

