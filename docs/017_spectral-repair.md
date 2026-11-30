# Spectral repair

Ported from the Quest 30 tutorial. Modules are in [src/Fourier/Repair](../src/Fourier/Repair).

## 1. Predict a sign from a short interval

Three commuting queries have eigenvalues $+1$ or $-1$. Record their exponents as three bits $k$. For an ordinary row with shift $\beta$, let $c$ count the ones in $k \oplus \beta$. On the interval $1\le c\le 2$, the linear polynomial $2c-3$ gives $-1$ at $1$ and $+1$ at $2$. Multiplying by $(-1)^{|\beta|}$ undoes the shift.

| Shift β | c when k = 000 | Predictor | c when k = 001 | Predictor |
|---|---:|---:|---:|---:|
| 000 | 0 | −3 | 1 | −1 |
| 001 | 1 | +1 | 0 | +3 |
| 010 | 1 | +1 | 2 | −1 |
| 011 | 2 | +1 | 1 | −1 |

The target is $+1$ in the first column of predictions and $-1$ in the second. Exactly one of the four rows misses at each frequency, and its position changes. All four rows can carry different data.

For a wider window, take the first $d+1$ coefficients of $(1+T)^{c-\mathrm{lo}}$. On the window this is a polynomial of degree at most $d$ in the bits, so Horner evaluation at $t$ gives $(1+t)^{c-\mathrm{lo}}$. Each bit contributes a factor $1+bT$, and the coefficient of degree $h$ uses at most $h$ bits. A negative start uses the inverse series, computed by the recurrence $g_0=f_0$, $g_j=f_j-g_{j-1}$. The coefficients stay integral even when $d!$ vanishes in the ring ([Prediction.agda](../src/Fourier/Repair/Prediction.agda)). With $t=-2$, $(1+t)^k=(-1)^k$ is the sign ([Binary.agda](../src/Fourier/Repair/Binary.agda)).

## 2. Repair one frequency

At one frequency let $p_i$ be the predictor on row $i$, $z$ the desired scalar and $x_i$ the input. Subtracting the checks of $x$ times $z$ from the checks of $px$ gives the checks of the error $e_i=(p_i-z)x_i$. These recover $e$ on the selected rows ([Vandermonde recovery](016_vandermonde-recovery.md)).

Set $g(y)=y-u(y^{\ell+1}-y)$, where $u\ell=1$. The Hermite factorization gives $g(y)-z=(y-z)^2D(y)$ whenever $z^\ell=1$ ([Hermite factorization](015_hermite-factorization.md)). Interpolate coefficients $a$ whose evaluation $v_i$ equals $D(p_i)e_i$ on the selected rows (`Checks.Table.lift-at`). The output $g(p_i)x_i-p_iv_i+zv_i$ then differs from $zx_i$ by $(p_i-z)(D(p_i)e_i-v_i)$. The first factor vanishes on the rows where the prediction is right, and the second on the selected rows. No inverse of $p_i-z$ is used ([Local.agda](../src/Fourier/Repair/Local.agda)).

## 3. A root of order four

Modulo 17, $4^2=-1$ and $4^4=1$. For order four the Hermite scalar is $u=13$, the inverse of $4$. Take nodes $(0,4,8)$, input $(3,5,2)$, predictions $(3,5,4)$ and target $4$. The first two rows need repair. The error amplitudes are $((3-4)\cdot 3,(5-4)\cdot 5,0)=(14,5,0)$, with zeroth and first checks $2$ and $3$. The two-node system recovers $5$ at node $4$, then $14$ at node $0$. The local repair returns $(12,3,8)=4\cdot(3,5,2)$. Agda checks this by evaluation ([OrderFour.agda](../src/Fourier/Repair/OrderFour.agda)).

## 4. All frequencies in ordinary coordinates

The program never computes a spectrum. It applies the predictor `P`, forms the two check blocks from the ordinary rows, and sends back the interpolated corrections and $z$ times them through the inverse basis change. Because the checks commute with the basis change and `P` acts diagonally, the one-frequency argument applies at every frequency at once; `exact` states the result in ordinary coordinates ([Program.agda](../src/Fourier/Repair/Program.agda)).

## 5. A product of binary queries

Specialize the predictor to the sign predictor of section 1. The target at frequency $\nu$ is the product of the query signs, and the rows outside the window are exactly the exceptional rows. `BinaryRepair.Product.With.correct` concludes that the repaired output is the composition of the queries on each row. `Windows.Automatic` computes the exceptional rows from the bit labels, given inverses of the differences of all nodes ([BinaryRepair.agda](../src/Fourier/Repair/BinaryRepair.agda), [Windows.agda](../src/Fourier/Repair/Windows.agda)).

## 6. Example: two points modulo 17

Use the two-point Fourier transform $(a,b)\mapsto(a+b,a-b)$ modulo 17, with inverse factor $9=2^{-1}$. The first two queries are the identity. The third is convolution with $(0,1)$, which exchanges $a$ and $b$; the convolution theorem gives its multipliers $+1$ and $-1$. Repair on four rows gives:

| Input | Repaired output |
|---|---|
| (1,2) | (2,1) |
| (3,5) | (5,3) |
| (7,11) | (11,7) |
| (13,16) | (16,13) |

`exact-swap` proves the swap for every input, and `demo-correct` derives this table from it ([Example.agda](../src/Fourier/Repair/Example.agda)).

## 7. Cyclic NTT

For the cyclic transform of length $p$ with root $q$, translation by $t$ is convolution with the impulse at $t$. The convolution theorem gives its multiplier $q^{\nu t}$ at frequency $\nu$, and $(q^{\nu t})^p=1$. So the order needed by the Hermite filter is the length $p$ itself, and the program of section 4 computes the translation exactly. `repair-shift` identifies the repaired operator with the shift in ordinary coordinates, using cyclic Fourier inversion ([CyclicShift.agda](../src/Fourier/Repair/CyclicShift.agda)).

## References

* The constructive Quest 30 development, from which these modules are ported.
* [OpenAI/math, finite Fourier repair](https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/LinearAlgebra/FiniteFourier): `hermiteFilter_factor`, `repairCheck_leftInverse`, `exists_correct_hermiteRepairProgram`, `exists_correct_queryPencilRepair`.

The concentration bounds and the asymptotic circuit theorem of the Lean development are not formalized here.
