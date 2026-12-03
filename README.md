# Finite Fourier theory in Agda

Constructive proofs of finite Fourier identities. Uses commutative rings from Agda standard lib.

The goal: develop reusable mathematics for number-theoretic transforms, cryptography and error-correcting codes.

Depends on the Agda standard library 2.4.1, agda-polynomial-algebra and agda-number-theory (modular arithmetic and multiplicative orders); register them in `~/.agda/libraries`. CI pins both libraries in [agda.yml](.github/workflows/agda.yml).

## Results

### Finite sums, linearity, exchange of summation and Kronecker delta.

[FiniteSums.agda](src/Algebra/FiniteSums.agda):

Finite-sum identities over arbitrary commutative rings (including finite fields, polynomial rings e.g. numbers module 5).

Uses equality `≈` from the ring (setoid equality).

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `select : ∀ n (i : Fin n) (f : Fin n → Carrier) → sum n (λ j → delta i j * f j) ≈ f i` | Kronecker delta selection | A delta-weighted sum selects one entry. |
| `delta-sym : ∀ {n} (i j : Fin n) → delta i j ≈ delta j i` | Delta symmetry | Equality of indices is symmetric. |

Agda stdlib wrappers:

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `sum-cong : ∀ n (f g : Fin n → Carrier) → (∀ i → f i ≈ g i) → sum n f ≈ sum n g` | Congruence | Pointwise equal functions have equal sums. |
| `sum-zero : ∀ n → sum n (λ _ → 0#) ≈ 0#` | Zero sum | Summing zeros gives zero. |
| `sum-add : ∀ n (f g : Fin n → Carrier) → sum n (λ i → f i + g i) ≈ sum n f + sum n g` | Additivity | A sum distributes over addition. |
| `sum-mulˡ : ∀ n c (f : Fin n → Carrier) → sum n (λ i → c * f i) ≈ c * sum n f` | Left linearity | A constant factor can be taken outside a sum. |
| `sum-mulʳ : ∀ n c (f : Fin n → Carrier) → sum n (λ i → f i * c) ≈ sum n f * c` | Right linearity | The corresponding right multiplication law. |
| `sum-swap : ∀ m n (f : Fin m → Fin n → Carrier) → sum m (λ i → sum n (f i)) ≈ sum n (λ j → sum m (λ i → f i j))` | Exchange of finite sums | Rows and columns can be summed in either order. |

See: [Conrad]; [OpenAI FourierIdentities.lean] `Spectral.freq_congr`, `freq_add`, `freq_scale` and `freq_back`.

## Orthogonality and Fourier inversion

Inversion argument generalized from complex numbers to commutative rings, with orthogonality and the required multiplicative inverse supplied explicitly.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `fixed-by-unit-implies-zero : ∀ q inv s → inv * (q + (- 1#)) ≈ 1# → q * s ≈ s → s ≈ 0#` | Cancellation | If multiplying by `q` leaves a value unchanged and `q − 1` is invertible, that value is zero. |
| [`character-sum-zero`](src/Fourier/Orthogonality.agda) | Character cancellation under translation | A character sum vanishes when translation preserves the sum and scales it by an appropriate factor. |
| [`unnormalized-inversion`](src/Fourier/Inversion.agda) | $LK=sI \implies L(Kf)=sf$| Applying the forward and backward transforms recovers the original input multiplied by a constant. |
| [`normalized-inversion`](src/Fourier/Inversion.agda) | $s^{-1}L(Kf)=f$| Removing the scaling factor recovers the original input exactly. |

See: [Conrad]; [OpenAI FourierIdentities.lean] `Spectral.orth`, `freq_back` and `freq_inv`;  [Mathlib Orthogonality.lean] `AddChar.expect_eq_ite`.

## Convolution and two-point Fourier transform

[Convolution](src/Fourier/Convolution.agda) over commutative rings.
The convolution theorem requires a multiplicative kernel, but
neither orthogonality nor division.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `convolution-hom` | $\widehat{f*g}=\hat f\cdot\hat g$ | Convolution becomes pointwise multiplication. |

[Two-point Fourier transform](src/Fourier/Two.agda)
on the cyclic group of order two.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `orthogonality : OrthogonalPair 2 two K K` | $K^2=2I$ | The two character rows are orthogonal. |
| `roundtrip : (f : Fin 2 → Carrier) (x : Fin 2) → transform K (transform K f) x ≈ two * f x` | $K(Kf)=2f$ | Applying the transform twice doubles the input. |
| `inversion` | $2^{-1}K(Kf)=f$ | Exact recovery when 2 is invertible. |
| `convolution-theorem` | $\widehat{f*g}=\hat f\cdot\hat g$ | XOR [convolution](https://en.wikipedia.org/wiki/Convolution_theorem) becomes pointwise multiplication. |

See: [Conrad] exercise 4.10(b) p. 18; [OpenAI FourierIdentities.lean] `Spectral.freq_cyclic`

## Number-theoretic transforms

[Examples](src/Fourier/Examples.agda) computed modulo 17.

| Agda theorem | Meaning |
|---|---|
| `four` | Four-point NTT. |
| `eight` | Eight-point NTT. |
| `product` | Polynomial multiplication using an NTT. |
| `nonorthogonal-sum` | Counterexample to orthogonality modulo 15. |

See: [Pollard].

## Character orthogonality

[Characters](src/Fourier/Characters.agda) of finite abelian groups
with values in a commutative ring.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `annihilates-sum` | $(\chi(t)-1)\sum_x\chi(x)=0$ | Character differences annihilate the character sum. |
| `character-zero` | $\sum_x\chi(x)=0$ | The sum vanishes when the differences have trivial common annihilator. |
| `gram` | $\sum_k U_x(k)V_y(k)=m\delta_{xy}$ | Orthogonality of reciprocal, separating character families. |

See: [Conrad]; [Mathlib Orthogonality.lean] `AddChar.expect_eq_ite`; Agda stdlib [CommutativeMonoid.Sum](https://github.com/agda/agda-stdlib/blob/v2.4.1/src/Algebra/Properties/CommutativeMonoid/Sum.agda): `∑-permute`.

## Bicharacters and Fourier equivalence

[Bicharacters](src/Fourier/Pairing.agda) and
[Fourier duality](src/Fourier/Duality.agda).

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `left-gram` | $LK=nI$ | Column orthogonality. |
| `right-gram` | $KL=nI$ | Row orthogonality. |
| `matrix-linear` | Linearity | The transform preserves addition and scalar multiplication. |
| `equivalence` | $K^{-1}=n^{-1}L$ | Mutually inverse linear transforms when [both character](https://en.wikipedia.org/wiki/Bicharacter) families separate and the group order is invertible. |

See: [Conrad]; [Mathlib ZMod.lean].

## Cyclic Fourier inversion

[Cyclic Fourier transforms](src/Fourier/Cyclic.agda)
over integral domains containing a primitive root of unity.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `Root.table` | $K(k,x)=q^{kx}$ | Character table generated by a root of unity. |
| `Root.injective` | $q^i=q^j\implies i=j$ | Distinct indices give distinct powers of a [primitive root](https://en.wikipedia.org/wiki/Root_of_unity). |
| `Root.cyclic-inversion` | $K^{-1}=n^{-1}L$ | Fourier inversion when the length is invertible. |

See: [Pollard]; [Isabelle NTT]; [Mathlib NTT PR #41924]

## Group convolution

[GroupConvolution.agda](src/Fourier/GroupConvolution.agda)

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `fiber-sum` | $(f*g)(z)=\sum_x f(x)g(z-x)$ | Reduces convolution to a single sum. |
| `convolution-transform` | $\widehat{f*g}=\hat f\cdot\hat g$ | Fourier transforms turn group convolution into pointwise multiplication. |

See: [Conrad]; Wiki [circular convolution](https://en.wikipedia.org/wiki/Circular_convolution); [OpenAI FourierIdentities.lean]: `Spectral.freq_cyclic`.

## Additive characters and character filters

[AdditiveKernel.agda](src/Fourier/AdditiveKernel.agda),
[Filters.agda](src/Fourier/Filters.agda)

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `primitive-inversion` | $LK=nI$ | Fourier inversion from a primitive additive character and regularity of nonzero coefficients. |
| `primitive-duality` | $K^{-1}=n^{-1}L$ | Two-sided inversion when the group order is invertible. |
| `filter-count` | Fourier reconstruction | Recover the multiplicity of each element in a coefficient ring. |
| `absent`, `present` | Membership indicator | Recover set membership from its spectrum, assuming an injective enumeration for `present`. |
| `vanishes`, `survives` | Coset character sums | Only characters trivial on the subgroup survive, when nontrivial restrictions satisfy separation. |

See: [OpenAI FiniteFourier.lean] `transform_inversion`; [Mathlib AddCharacter.lean] `sum_mulShift`; [Compressed GRH LocalHomUnit.lean] `sum_addChar_dotProduct`, `sum_addChar_trace_mul`.

## Fourier algebra isomorphism

[Algebra.agda](src/Fourier/Algebra.agda)

| Agda theorem | Meaning |
|---|---|
| `fourier-isomorphism : Hom.IsRingIsomorphism to` | Fourier transformation is a ring isomorphism between convolution and pointwise multiplication. |
| `inverse-coordinates` | A convolution inverse becomes a pointwise reciprocal. |
| `synthesize-inverse` | Construct a convolution inverse from pointwise reciprocals. |

Requires a separated bicharacter and an invertible group order.

See: [Nicholson]; Agda stdlib: `Algebra.Construct.Pointwise`, `Algebra.Morphism.RingMonomorphism`.

## Hermite spectral repair

[Hermite.agda](src/Fourier/Hermite.agda) proves a division-free second-order factorization for the power filter over any commutative ring. Given `u * nat n ≈ 1#` and `z ^ n ≈ 1#`, the discrepancy factors as `(x - z)` on both sides. The coefficient is computed by the recursive second divided difference `curvature`; no polynomial division or field structure is required.

The exact signature is:

```agda
factor : ∀ n u z → u * nat n ≈ 1# → z ^ n ≈ 1# → ∀ x →
  filter n u x ≈ z + (x - z) * (quotient n u z x * (x - z))
```

The proof evaluates the division-free factorization pointwise; [Lean's hermiteFilter_factor](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier/PrimeRepair.lean) states the analogous identity in the polynomial ring.

## Vandermonde recovery

[Vandermonde.agda](src/Fourier/Vandermonde.agda) recovers amplitudes $x_i$ at known nodes $r_i$ from the power sums $h_j=\sum_i r_i^{\,j}x_i$ for $j=0,\dots,n-1$. Only the differences of the nodes need inverses, given as `Units` from the agda-polynomial-algebra library. Zero may be a node.

```agda
recover-correct : ∀ {n} (nodes : Vec Carrier n) (gaps : N.Units nodes) x h →
  (∀ j → h j ≈ check nodes x (F.toℕ j)) → ∀ i → recover nodes gaps h i ≈ x i
```

`recover` pairs the checks with the coefficients of the Newton interpolant of the delta function at node `i`. `pair-checks` shows that this pairing evaluates the interpolant at every node, so `at-nodes` and `select` finish the proof. No determinant is computed. [VandermondeExamples.agda](src/Fourier/VandermondeExamples.agda) recovers three amplitudes modulo 17.

## Spectral repair

Constructive core of the spectral repair theorem: a predictor that is correct at most rows of each frequency, together with two blocks of power-sum checks, computes a transform exactly on every row. [Tutorial](docs/017_spectral-repair.md)

### Binary sign prediction

[Prediction.agda](src/Fourier/Repair/Prediction.agda), [Binary.agda](src/Fourier/Repair/Binary.agda)

| Agda theorem | Meaning |
|---|---|
| `predict-window : ∀ {m} (bs : Vec Bool m) u d k t → Offset u (count bs) k → k ≤ d → eval (polynomial m d t (shift-start u)) (map bit bs) ≈ k Power.× (1# + t)` | A squarefree polynomial of degree at most `d` evaluates to $(1+t)^k$ on inputs of weight `lo + k`, for $0\le k\le d$. The lower endpoint is a signed integer. |
| `predict-correct : ∀ {m} (β k : Vec Bool m) lo d offset → Offset lo (count (zipWith _xor_ β k)) offset → offset ≤ d → predict β k lo d ≈ phase k` | On a row shifted by `β`, the predictor gives the product of the original signs inside the window. |

The coefficients are binomial coefficients of $(1+T)^{c-\mathrm{lo}}$, computed by Pascal recurrences, so they stay integral even when $d!$ vanishes in the ring.

Each query enters through `Queries.variable-op b Q`, the polynomial $\tfrac12-\tfrac12\operatorname{sign}(b)\,X$ evaluated at $Q$ with `Diagonal.apply`; its action on each frequency is the instance of `Diagonal.diagonal-eval` (below) at the eigenvalue $\operatorname{sign}(k_\nu)$.

### Repair at one frequency

[Checks.agda](src/Fourier/Repair/Checks.agda), [Local.agda](src/Fourier/Repair/Local.agda), [OrderFour.agda](src/Fourier/Repair/OrderFour.agda)

| Agda theorem | Meaning |
|---|---|
| `Checks.Table.lift-at : ∀ v k → lift xs (coefficients v) (embed q k) ≈ v k` | Interpolate prescribed values on the selected rows, pad the coefficients and evaluate: the values come back. |
| `Local.At.With.correct : Off rows (λ i → p i ≈ z) → u * nat order ≈ 1# → z ^ order ≈ 1# → ∀ x hp hx → (∀ h → hp h ≈ check nodes (λ i → p i * x i) (F.toℕ h)) → (∀ h → hx h ≈ check nodes x (F.toℕ h)) → ∀ i → let y = p i; v = lift nodes (first hp hx) i in (filter order u y * x i - y * v) + z * v ≈ z * x i` | Two check blocks cancel the prediction error at every row. Each row may carry an independent input. |
| `OrderFour.example₄ : demo₄ E.≡ (12 ∷ 3 ∷ 8 ∷ [])` | Repair at a fourth root of unity modulo 17 with two exceptional rows, computed by evaluation. |

The proof combines `recover-correct` (Vandermonde recovery) with `factor` (Hermite factorization). No inverse of $p_i - z$ is used.

### Linearity of the check table

[TableLinearity.agda](src/Fourier/Repair/TableLinearity.agda)

```agda
-- in Combination.At
first-mix : ∀ h k h′ k′ i →
  lookup (first (λ j → mix (h j) (h′ j)) (λ j → mix (k j) (k′ j))) i ≈
  mix (lookup (first h k) i) (lookup (first h′ k′) i)
```

On arbitrary check blocks, the first output of the table preserves `mix a b = a + c * b` in both inputs at once. The proof uses uniqueness of Newton interpolation (`recover`).

### Full-rate repair in ordinary coordinates

[Program.agda](src/Fourier/Repair/Program.agda)

```agda
-- in Coordinates.Repair.Run.Proof
exact : ∀ j i → output j i ≈ from (λ ν → z ν * to (X j) ν) i
```

Given a linear equivalence `to`/`from` (the Fourier basis), a predictor `P` acting diagonally with multipliers `p ν j`, targets `z ν` with `z ν ^ order ≈ 1#`, `u * nat order ≈ 1#`, and agreement of `p` with `z` off the selected rows at each frequency, the program computes multiplication by `z` at every frequency on every row. The batch may be empty and the selections may be smaller than the table budget.

### Exact binary query product

[BinaryRepair.agda](src/Fourier/Repair/BinaryRepair.agda), [Windows.agda](src/Fourier/Repair/Windows.agda), [TwoPoint.agda](src/Fourier/Repair/TwoPoint.agda), [Example.agda](src/Fourier/Repair/Example.agda)

| Agda theorem | Meaning |
|---|---|
| `BinaryRepair.Product.With.correct : (∀ j x ν → to (lookup qs j x) ν ≈ sign (lookup ks j ν) * to x ν) → ∀ X i a → apply-all X i a ≈ sequence qs (X i) a` | If each query acts by a known sign at each frequency, the repaired output on every independent row is the composition of the queries. |
| `Windows.Automatic.window : Newton.Units nodes → ∀ ν → Product.Window ν` | Compute the exceptional rows at each frequency from the bit labels; the budget is the largest count over all frequencies. |
| `Example.exact-swap : ∀ X i a → Repair.apply-all X i a ≈ swap (X i) a` | For every four-row input modulo 17, repair implements the cyclic shift on each row. |

Parameters: a linear equivalence (the common basis), an inverse of 2, row nodes and shifts, a signed window start and degree bound, the query operators and their spectral bit labels. A window at each frequency supplies the selected rows, unit differences of their nodes, a size bound, and evidence that the other rows lie inside the window.

### Cyclic NTT and convolution

[CyclicShift.agda](src/Fourier/Repair/CyclicShift.agda)

```agda
-- in Root.With.Repair, for the cyclic group of order p = suc m
repair-shift : ∀ X j i → Run.output X j i ≈ shift (X j) i
```

For a cyclic NTT with root `q` of period `p`, `shift` is convolution with the impulse at `t`. Its multiplier at frequency `ν` is $z_\nu=q^{\nu t}$ (`shift-law`, from `convolution-hom`), and $z_\nu^{\,p}=1$ (`root-law`). A predictor that is diagonal in the NTT basis and agrees with $z$ off the selected rows therefore repairs to the cyclic shift. Requires the hypotheses of `Root.cyclic-inversion` and an inverse of $p$.

### Lean–Agda comparison

Lean names use the namespace `OAI.LinearAlgebra.FiniteFourier`; Agda’s `≈` is the ring's setoid equality.

| Agda result | Lean result | Relationship |
|---|---|---|
| `Fourier.Hermite.factor` | [`hermiteFilter_factor`](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier/PrimeRepair.lean) | Both use the same filter over a commutative ring. Lean proves `(X - C z)²` divides the discrepancy. Agda computes the quotient and proves the identity at each `x`. |
| `Fourier.Vandermonde.recover-correct` | [`repairCheck_leftInverse`](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier/PrimeRepairVandermonde.lean) | Lean constructs a left inverse for `j ≤ s` selected columns using a Vandermonde minor. Agda recovers `n` amplitudes from `n` checks by Newton interpolation. Both require unit node differences. |
| `Local.At.With.correct` | [`exists_hermiteRepairTable`](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier/PrimeRepair.lean) | Agda specializes Lean’s repair identity to power-sum checks. Lean assumes a left inverse; Agda computes recovery and interpolation coefficients from unit differences on the selected nodes. |
| `Coordinates.Repair.Run.Proof.exact` | [`exists_correct_hermiteRepairProgram`](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier/PrimeRepairProgram.lean) | Agda generalizes the node assumption: differences need units only within each selected set. It specializes the coordinate space to finite vectors and takes the selections as input. Lean allows any module linearly equivalent to a function space and requires unit differences between all nodes. |
| `BinaryRepair.Product.With.correct` | [`exists_correct_queryPencilRepair`](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier/PrimeFullRepair.lean) | Agda specializes query spectra to binary signs but generalizes the coefficient field to a commutative ring with invertible 2. It takes windows as input. Lean constructs query-pencil stages under primitive-root and size assumptions. |

The [tutorial](docs/017_spectral-repair.md) derives `predict-window` from Pascal recurrences and the binomial identity. The modulo 17 examples compute the repaired outputs by evaluation.

## Polynomial selectors

[Diagonal.agda](src/Fourier/Diagonal.agda), over any commutative ring. Operators are maps `Signal n → Signal n`; `to` is a linear map, such as a Fourier transform, in whose coordinates $Q$ acts diagonally.

| Agda | Mathematical content |
|---|---|
| `apply : ∀ {m n} → Vec Carrier m → Op n → Op n` | $p(Q)x$ for $p=c+Xq$, computed as $c\,x+q(Q)(Qx)$. |
| `diagonal-eval : ∀ {m Q μ} → Diagonal to Q μ → ∀ (p : Vec Carrier m) x ν → to (apply p Q x) ν ≈ eval p (μ ν) * to x ν` | If `to` sends $Q$ to multiplication by $\mu_\nu$, it sends $p(Q)$ to multiplication by $p(\mu_\nu)$. |
| `Select.select : ∀ y x ν → to (apply (selector y) Q x) ν ≈ y (c ν) * to x ν` | If every eigenvalue is one of the nodes and node differences are units, the Newton interpolant of $y$ (agda-polynomial-algebra's `Polynomial.Newton`) multiplies frequency $\nu$ by $y$ at its node. An indicator $y$ gives the projection onto one eigenvalue. |

[Selectors.agda](src/Algebra/Selectors.agda), over any ring, for orthogonal idempotents $E_\pm$ ($E_\pm^2=E_\pm$, $E_+E_-=E_-E_+=0$) and $\sigma=E_+-E_-$.

| Agda | Mathematical content |
|---|---|
| `σ-square`, `select₊`, `select₋` | $\sigma^2=E_++E_-$, $\sigma^2+\sigma=2E_+$, $\sigma^2-\sigma=2E_-$. |
| `Homogeneous.homogeneous₊`, `Homogeneous.homogeneous₋` | If $x$ commutes with $E_\pm$ and $Z=x\sigma$, then $Z^2\pm xZ=2x^2E_\pm$. |

The homogeneous identities are "Z² ± xZ = 2x²E±" of Lemma 3.2(c) in [A counterexample to the invariant subspace problem on ℓ²][isp], Lean's [`Z_sq_add_smul_xZ`][Lemma2Split.lean], there for block-diagonal operators on $K^D$ with $E_+$, $E_-$ the projections onto the last and the first slot. Here they hold in any ring. The selector $s(s+1)/2$ is the Lagrange interpolant of the indicator of $1$ on the eigenvalues $1,-1,0$ of $\sigma$; [SelectorExamples.agda](src/Fourier/SelectorExamples.agda) computes it over $\mathbb F_{17}$ by `Select` as $9s+9s^2$ and checks by `refl` that it keeps exactly the coordinates with eigenvalue $1$.

## Character completeness

Every character occurs in an injective Fourier table over
a nontrivial integral domain with decidable equality.

| Agda theorem | Meaning |
|---|---|
| [`Basis.complete`](src/Fourier/Complete.agda) | Constructively find the index of any character in the table. |
| [`RootDual.unique`](src/Fourier/CyclicDual.agda) | Distinct indices define distinct cyclic characters. |
| [`RootDual.enumerate`](src/Fourier/CyclicDual.agda) | Enumerate all cyclic characters using a primitive root of unity, assuming the group order is invertible. |

See: [Conrad]; [Mathlib Duality.lean]
`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`.

## Constructive enumeration

[CyclicDual.agda](src/Fourier/CyclicDual.agda)

Given an unknown character, search the table for a matching row.

Completeness guarantees that a match exists.
Uniqueness guarantees that exactly one index matches.

`RootDual.enumerate` returns the index together with
a proof that the character agrees with that row.

## Product-group Fourier transforms

[ProductTable.agda](src/Fourier/ProductTable.agda)

| Agda theorem | Mathematical content |
|---|---|
| `Restrict.factors` | Every character on a product group factors into characters on its two axes. |
| `Tables.complete` | Complete character tables on both axes give a complete product table. |
| `Tables.factorization` | The product Fourier transform equals successive transforms along each axis. |

See: [Conrad], [Good], [OpenAI ChineseRemainder.lean]: `Grove.gale_tide`, `Grove.graft_ford`.

[AlgebraExamples.agda](src/Fourier/AlgebraExamples.agda): over $\mathbb F_{17}$, `all-square` builds the complete character table of $C_2\times C_2$ from `enum2`, and `square-spectrum` computes its transform of $2x+y$.

The product factorization does not require coprimality.
The Good–Thomas FFT additionally requires a CRT reindexing
between cyclic and product coordinates.

## Quotient characters

[QuotientFilter.agda](src/Fourier/QuotientFilter.agda)

A character trivial on the kernel of a quotient map
factors uniquely through that quotient.

| Theorem | Result |
|---|---|
| `Descend.factors`, `Descend.unique` | Universal property of character descent. |
| `all-trivial`, `distinct-pulls` | Complete, distinct enumeration of characters trivial on the kernel. |
| `average` | Character average gives the kernel indicator. |
| `scaled-coset` | Character sum detects membership in a coset. |

[ParityFilter.agda](src/Fourier/ParityFilter.agda): for $C_4\to C_2$ over $\mathbb F_{17}$, `computed` evaluates the normalized sum of the two pulled-back characters to $(1,0,1,0)$, the indicator of the kernel.

Constructive counterpart of [OpenAI RayOrthogonality.lean],
`sum_characters_unit` and `average_characters`,
using an explicit quotient and section.

Related to [Alpöge–Claude ChBalance.lean] and [Conrad].

The point filter in [Filters.agda](src/Fourier/Filters.agda)
is the special case of `scaled-coset` where the quotient
map is the identity.

## Weighted finite sums

[WeightedSums.agda](src/Algebra/WeightedSums.agda) over commutative rings.
Here `moment w f` is the sum of pointwise products, and `count h` counts the occurrences in an enumeration.

| Agda theorem | Mathematical content | Meaning |
|---|---|---|
| `two-level : ∀ {n} b s (h f : Fin n → Carrier) → moment (λ x → b + s * h x) f ≈ b * sum n f + s * moment h f` | Linearity in the weights | Separate a constant background from an excess. |
| `integrate-count : ∀ {m n} (h : Fin m → Fin n) f → moment (count h) f ≈ sum m (λ i → f (h i))` | Summation against multiplicities | Repeated samples are counted correctly. |

## Translation-invariant weights

[InvariantWeight.agda](src/Fourier/InvariantWeight.agda)

| Agda theorem | Meaning |
|---|---|
| `annihilates` | Weight-preserving translations constrain character sums. |
| `coset-cancel` | Character separation forces weighted sums to vanish. |
| `ordinary` | Ordinary character orthogonality is the constant-weight case. |

See: [Conrad].

## Counting measures

[CountingMeasure.agda](src/Fourier/CountingMeasure.agda)

| Agda theorem | Meaning |
|---|---|
| `analysis-count` | Fourier transform of a counting measure. |
| `invert-count` | Recover multiplicities using Fourier inversion. |
| `weighted-count` | Derive the existing counting theorem from inversion. |

## Weighted character selectors

[WeightedSelector.agda](src/Fourier/WeightedSelector.agda),
[NormalizedSelector.agda](src/Fourier/NormalizedSelector.agda).

| Agda theorem | Meaning |
|---|---|
| `principal`, `retained`, `discarded` | Compute the three character coefficients. |
| `retained-ratio` | Denominator-cleared identity for the retained coefficient. |
| `lemma6-1` | Fourier expansion of a normalized weighted average. |

Inspired by Lemma 6.1 of *Dirichlet L-functions and the Critical Line*
and the Alpöge–Claude Lean development.

The finite algebra is generalized to commutative rings.
The arithmetic and analytic estimates are outside the scope.

## Autocorrelation and flat spectra

[Autocorrelation.agda](src/Fourier/Autocorrelation.agda),
[FlatSpectrum.agda](src/Fourier/FlatSpectrum.agda).

| Agda theorem | Meaning |
|---|---|
| `autocorrelation` | Transform correlation into a product of spectra. |
| `spectrum` | Compute the spectrum of a two-level correlation. |
| `flat` | Impulse autocorrelation gives a flat spectrum. |
| `row-sum-square` | The squared row sum equals the impulse height. |
| `augmentation-square` | Integer circulant Hadamard row-sum constraint. |

Reuses the weighted-sum identity from the character selector.
Requires neither Fourier inversion nor division.

See: OpenAI's CirculantHadamard/CyclicNorm.lean,
`augmentation_sum_sq_of_norm`.

# Weighted Fourier examples

[WeightedExamples.agda](src/Fourier/WeightedExamples.agda)

| Agda theorem | Meaning |
|---|---|
| `multipliers` | Compute weighted Fourier multipliers modulo 17. |
| `all-signals` | Verify the selector for every four-element signal. |
| `flat-row` | Verify the flat spectrum of a cyclic row. |

## Number-theoretic transforms for $X^n+1$

The `NTT.*` modules prove the fast negacyclic transforms used by ML-KEM and ML-DSA, over any commutative ring with the required roots. Polynomials and negacyclic products come from agda-polynomial-algebra; residues and orders from agda-number-theory. [Tutorial](docs/018_negacyclic-ntt.md).

| Agda | Mathematical content |
|---|---|
| [`NTT.Butterfly.butterfly-roundtrip`](src/NTT/Butterfly.agda) | If $z'z=-1$, the Gentleman–Sande butterfly $(u,v)\mapsto(u+v,\,z'(v-u))$ maps $(a+zb,\,a-zb)$ to $(2a,2b)$. |
| [`NTT.VectorButterflyEvaluation`](src/NTT/VectorButterflyEvaluation.agda) `eval-plus`, `eval-minus` | The coefficientwise butterfly outputs $a \pm zb$ evaluate to $a(x) \pm z\,b(x)$. |
| [`NTT.Radix2Inverse.scaled-recover`](src/NTT/Radix2Inverse.agda) | For a twiddle schedule with $z'z=-1$ at every node and $f \cdot 2^h = 1$, the inverse layers recover the input of the forward layers. |
| [`Fourier.ScheduleInverse.product-correct`](src/Fourier/ScheduleInverse.agda) | $\mathrm{NTT}^{-1}(\mathrm{NTT}(a)\odot\mathrm{NTT}(b)) = ab$ in $R[X]/(X^{2^h}+1)$, modulo the ring equality, when each twiddle squares to its parent's (`RootSchedule`). |
| [`NTT.Radix2Modular.product-exact`](src/NTT/Radix2Modular.agda) | Over $\mathbb{Z}_q$ with canonical representatives the product equation holds as an equality of vectors. |
| [`NTT.Radix2Certificates`](src/NTT/Radix2Certificates.agda) | Decision procedures for the two schedule conditions on a table modulo $q$. |
| [`NTT.QuadraticConvolutionProduct.residue-product`](src/NTT/QuadraticConvolutionProduct.agda) | If $w^n=-1$, the residue map $R[X]/(X^{2n}+1)\to R[u]/(u^2-w)$ is multiplicative. It uses `Polynomial.Projection.split-map-eval` with the homomorphism $a\mapsto a+0u$. |
| [`NTT.QuadraticRing`](src/NTT/QuadraticRing.agda) | $R[u]/(u^2-w)$ as a `CommutativeRing`. |
| [`Fourier.Polynomial.evaluation-transform`](src/Fourier/Polynomial.agda) | Evaluation at $z^{2r+1}$ is row $r$ of the cyclic transform with kernel $z^2$ applied to $a_jz^j$. |
| [`Fourier.Unwind.Circuit.identify-as`](src/Fourier/Unwind.agda) | An inverse transform that recovers preimages of such a forward transform is given by the inverse Fourier formula, twisted by $z^{-j}$. |
| [`Fourier.Butterfly.forward-point`](src/Fourier/Butterfly.agda), [`Fourier.Twiddle`](src/Fourier/Twiddle.agda) `forward`, `roundtrip` | The butterfly at $z=1$ is the two-point Fourier transform; with twiddle $z$ it is that transform after scaling the input by $\mathrm{diag}(1,z)$, and its round trip follows from two-point inversion. |
| [`Fourier.PrimeCyclic.inversion`](src/Fourier/PrimeCyclic.agda) | Cyclic inversion over a prime field $\mathbb{Z}_p$, from agda-number-theory's `Prime.Field`. |

The transforms are executable functions on vectors; the schedules of ML-KEM (7 layers, quadratic leaves) and ML-DSA (8 layers) are instances in agda-ml-kem and agda-ml-dsa. Ported from the ML-KEM and ML-DSA development, where these modules were `Shared.*`.

## References

### Mathematical literature

- Keith [Conrad], *Characters of Finite Abelian Groups*, §4.
- P. J. [Nicholson], *Algebraic Theory of Finite Fourier Transforms* (1971), Theorem 3.1.
- J. M. [Pollard], *The Fast Fourier Transform in a Finite Field* (1971).
- I. J. [Good], *The Interaction Algorithm and Practical Fourier Analysis* (1958).
- J.S. [Milne], *Class Field Theory*.

### Related formalizations

- [OpenAI FourierIdentities.lean] - inversion and convolution.
- [OpenAI ChineseRemainder.lean] - product transforms and CRT.
- [OpenAI FiniteFourier.lean] - primitive additive characters.
- [OpenAI RayOrthogonality.lean] - quotient character filters.
- [Alpöge–Claude ChBalance.lean] - arithmetic character sums.
- Levent Alpöge (with Claude), Lean formalization of Riemman Hypothesis and Dirichlet GRH (2026), [Alpöge RH announcement]
- [Alpöge–Claude ChBalance.lean].
- [Compressed GRH LocalHomUnit.lean] - additive character orthogonality and matrix Fourier inversion.
- [Mathlib Orthogonality.lean] - character orthogonality.
- [Mathlib Duality.lean] - finite abelian group duality.
- [Mathlib MulChar Duality.lean] - multiplicative character duality.
- [Mathlib AddCharacter.lean] - primitive additive characters.
- [Mathlib ZMod.lean] - cyclic Fourier transforms.
- [Isabelle NTT], Thomas Ammer and Katharina Kreuzer - verified number-theoretic transforms.
- Artjoms Šinkarovs and Michael Rawson, [When Agda met Vampire], 2026 - FFT formalization in Agda.
- Thomas Ammer and Katharina Kreuzer. [Number Theoretic Transform][Isabelle NTT]. Archive of Formal Proofs, 2022.

[Conrad]: https://kconrad.math.uconn.edu/blurbs/grouptheory/charthy.pdf
[Nicholson]: https://doi.org/10.1016/S0022-0000(71)80014-4
[Pollard]: https://doi.org/10.1090/S0025-5718-1971-0301966-0
[Good]: https://doi.org/10.1111/j.2517-6161.1958.tb00300.x
[Milne]: https://www.jmilne.org/math/CourseNotes/CFT.pdf
[OpenAI FourierIdentities.lean]: https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Computability/FourierTransform/FourierIdentities.lean
[OpenAI ChineseRemainder.lean]: https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Computability/FourierTransform/ChineseRemainder.lean
[OpenAI FiniteFourier.lean]: https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/NumberTheory/DirichletL/FiniteFourier.lean
[OpenAI RayOrthogonality.lean]: https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/NumberTheory/DirichletL/RayOrthogonality.lean
[Alpöge RH announcement]: https://alpo.ge/remark.pdf
[Alpöge–Claude ChBalance.lean]: https://github.com/leanprover-community/riemann-hypothesis/blob/original/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChBalance.lean
[Compressed GRH LocalHomUnit.lean]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Lib/Weil/GaussSum/LocalHomUnit.lean
[Mathlib Orthogonality.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/FiniteAbelian/Orthogonality.lean
[Mathlib Duality.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/GroupTheory/FiniteAbelian/Duality.lean
[Mathlib MulChar Duality.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/MulChar/Duality.lean
[Mathlib AddCharacter.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LegendreSymbol/AddCharacter.lean
[Mathlib ZMod.lean]: https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/ZMod.lean
[Isabelle NTT]: https://isa-afp.org/entries/Number_Theoretic_Transform.html
[OpenAI PrimeRepairVandermonde.lean]: https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier/PrimeRepairVandermonde.lean
[When Agda met Vampire]: https://arxiv.org/abs/2602.18844
[Mathlib NTT PR #41924]: https://github.com/leanprover-community/mathlib4/pull/41924
[isp]: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf
[Lemma2Split.lean]: https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Lemma2Split.lean#L161
