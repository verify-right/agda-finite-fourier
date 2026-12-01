# Negacyclic number-theoretic transforms

Lattice cryptography multiplies in $R[X]/(X^n+1)$ with $n = 2^h$. A number-theoretic transform (NTT) turns that multiplication into $n$ independent multiplications, in $O(n \log n)$ ring operations. This tutorial explains the radix-2 transform proved in `NTT.*` and how it relates to the cyclic Fourier transforms of this library.

## Factoring $X^n + 1$ in layers

Suppose $\zeta$ satisfies $\zeta^{n} = -1$. Then

$$X^{2k} - \zeta^2 = (X^k - \zeta)(X^k + \zeta),$$

and starting from $X^n + 1 = X^n - \zeta^n$ we can split $h$ times until every factor is linear, $X - \zeta^{2r+1}$. Reducing a polynomial $a_{\text{low}} + X^k a_{\text{high}}$ modulo both factors of one split gives

$$a_{\text{low}} + \zeta\, a_{\text{high}} \quad\text{and}\quad a_{\text{low}} - \zeta\, a_{\text{high}},$$

which is the Cooley–Tukey butterfly $(a, b) \mapsto (a + \zeta b, a - \zeta b)$ applied coefficientwise. `NTT.VectorButterflyEvaluation.eval-plus` and `eval-minus` state this through evaluation: the outputs evaluate to $a_{\text{low}}(x) \pm \zeta\, a_{\text{high}}(x)$, which is $a(x)$ whenever $x^k = \pm\zeta$.

## The twiddle schedule

The library never fixes $\zeta$. A transform is a binary tree of depth $h$ with a twiddle at every node, and two checkable conditions make it correct:

- `RootSchedule`: each twiddle squared is its parent's twiddle (with $-1$ at the root), so the tree of splittings is the factorization above;
- `InverseSchedule`: each node has an inverse twiddle $z'$ with $z'z = -1$, which undoes the butterfly up to a factor 2 (`butterfly-roundtrip`).

With $f \cdot 2^h = 1$, `Fourier.ScheduleInverse.product-correct` gives $\mathrm{NTT}^{-1}(\mathrm{NTT}(a) \odot \mathrm{NTT}(b)) = ab$. For a concrete modulus, `NTT.Radix2Certificates` decides both conditions by evaluating the table, and `NTT.Radix2Modular.product-exact` turns congruence into equality of canonical vectors.

## Quadratic leaves

ML-KEM stops one layer early: $q = 3329$ has 256th but not 512th roots of unity, so the leaves are $X^2 - \gamma$ instead of linear factors. Multiplication in a leaf is multiplication in $R[u]/(u^2 - \gamma)$ (`NTT.QuadraticRing`). Mapping $a \mapsto a + 0u$ is a ring homomorphism, and evaluating at $u$ (where $u^{2n'} = \gamma^{n'} = -1$) is multiplicative, so the residue map is a homomorphism (`NTT.QuadraticConvolutionProduct.residue-product`).

## The Fourier view

Evaluating $a(X) = \sum_j a_j X^j$ at the odd powers $z^{2r+1}$ gives

$$a(z^{2r+1}) = \sum_j (z^2)^{rj} \cdot z^j a_j,$$

so the negacyclic transform is a cyclic transform with kernel $z^2$ (see [cyclic Fourier inversion](006_primitive-roots.md)) applied to the twisted input $z^j a_j$ (`Fourier.Polynomial.evaluation-transform`). The inverse transform is then forced: `Fourier.Unwind.Circuit.identify-as` shows that any procedure recovering preimages computes the twisted inverse Fourier formula.
