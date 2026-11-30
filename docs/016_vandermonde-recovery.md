# Vandermonde recovery from power sums

Let `R` be a commutative ring, let $r_0,\dots,r_{n-1}$ be known nodes and $x_0,\dots,x_{n-1}$ unknown amplitudes. The checks

$$
h_j=\sum_{i} r_i^{\,j}\,x_i,\qquad j=0,\dots,n-1,
$$

are the product of the transposed [Vandermonde matrix](https://en.wikipedia.org/wiki/Vandermonde_matrix) with $x$. We want $x$ back.

## Pairing checks with a polynomial

For a polynomial $p=\sum_j p_jX^j$, exchanging the two finite sums gives

$$
\sum_j p_j h_j=\sum_i p(r_i)\,x_i .
$$

This is `pair-checks`. Since $j$ starts at zero, the node zero is allowed.

## Cardinal polynomials

Choose $p$ with $p(r_k)=\delta_{ik}$. Then the pairing returns exactly $x_i$. Newton interpolation of the delta function at node $i$ computes such a $p$ in the agda-polynomial-algebra library (`interpolate`, `at-nodes`). It needs an inverse of each difference $r_j-r_k$ and nothing else. Over a field this means the nodes are distinct. No determinant is computed.

`recover nodes gaps h i` is the pairing of the checks $h$ with that interpolant, and `recover-correct` states that it equals $x_i$ whenever $h$ agrees with the checks of $x$.

## Example

In [VandermondeExamples.agda](../src/Fourier/VandermondeExamples.agda), modulo 17, the nodes $0,3,5$ carry amplitudes $1,4,7$. The checks are $12,13,7$. The inverses of $3$, $5$ and $2$ are $6$, $7$ and $9$. Agda computes the recovered amplitudes $1,4,7$ by evaluation.

## Context

This is the decoding step for errors at known positions in Reed–Solomon codes, where the power sums are the syndromes. The Lean development of the spectral repair theorem proves the same left inverse as `repairCheck_leftInverse` in [OpenAI/math PrimeRepairVandermonde.lean](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier/PrimeRepairVandermonde.lean), via a Vandermonde minor. The Agda proof and interpolation come from Quest 30. This repository reuses them; it does not add a new recovery theorem.
