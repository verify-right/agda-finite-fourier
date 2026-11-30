# Hermite factorization for a power filter

Let `R` be a commutative ring, let `n` be a natural number, and choose `u` and `z` satisfying

\[
u n = 1, \qquad z^n = 1.
\]

The filter

\[
H(x)=x-u(x^{n+1}-x)
\]

then obeys

\[
H(x)=z+(x-z)\,Q(x)\,(x-z)
\]

for a computable coefficient `Q(x)`. Thus both the value and first-order change of the filter at `z` agree with the constant `z`; its discrepancy has a repeated factor `x-z`.

The Agda module [Fourier.Hermite](../src/Fourier/Hermite.agda) works over an arbitrary commutative ring. Its `curvature` recursion computes the second divided difference without division, and `quotient` is `(- u) * curvature (suc n) z x`. The proof expands powers around `z` using the identity `x = z + (x - z)`, then uses `u * nat n = 1` and `z ^ n = 1` to cancel the linear term. No assumption that `n` itself is invertible is hidden: the inverse witness for its ring numeral is an explicit premise.

This is Hermite interpolation’s repeated-node factorization specialized to the power filter. The same mathematical result is formalized in Lean as `hermiteFilter_factor` in [OpenAI/math PrimeRepair.lean](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier/PrimeRepair.lean). The archived Quest 30 module is the source of this port; this repository’s contribution is reuse of that result within its Fourier library, not a new interpolation theorem.
