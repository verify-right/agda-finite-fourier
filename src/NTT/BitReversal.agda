{-# OPTIONS --safe --without-K #-}
-- Low-bit-first recurrence for reversal of exactly the specified number of bits.
module NTT.BitReversal where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)

half : Nat → Nat
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)
bit : Nat → Nat
bit zero = zero
bit (suc zero) = suc zero
bit (suc (suc n)) = bit n
pow2 : Nat → Nat
pow2 zero = 1
pow2 (suc n) = 2 * pow2 n
reverseBits : Nat → Nat → Nat
reverseBits zero n = zero
reverseBits (suc bits) n = bit n * pow2 bits + reverseBits bits (half n)
