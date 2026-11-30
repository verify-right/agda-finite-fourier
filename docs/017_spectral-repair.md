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
