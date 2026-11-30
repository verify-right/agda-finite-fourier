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
