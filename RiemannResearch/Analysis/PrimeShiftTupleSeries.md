# Summing the reversible pair mask and inverting its Mellin moments

This continues the [reversible tuple argument](PrimeShiftReversible.md).
The results are conditional on RH where indicated. Dirichlet GRH is
used for the progression grid only. The growth of the series for
the actual primes is open.

## 1. The signed sum

Use the width-two projection, height $H=X\log^2 X$, and anchors
$X<p\le 2X$ with $p$ prime and $p\equiv5\bmod 6$. With
$X=2^j$, the dyadic observation is

$$
M_j=\sum_p V_{d_j}(\mathcal R_X^{(2)}(p)),\qquad
V_0(t)=t^4,\quad V_{m+1}(t)=V_m(t)^2(3-2V_m(t)),
$$

where $d_j=1+\lfloor\log_2(2j)\rfloor$ for $j\ge1$ and $d_0=1$.
For the starting convention used here put

$$
E_J=2^J+2,\quad
D_J=\operatorname{rank}C_{E_J},\quad
\Delta_j=D_{j+1}-D_j,\quad
e_j=M_j-\Delta_j,\quad S_J=\sum_{0\le j<J} M_j .
$$

The rank counts twin pairs whose larger member is at most $E_J$.
In particular $D_0=0$. Thus for every $J$, including small cutoffs,

$$
S_J-D_J=\sum_{j<J} e_j.
$$

Under RH, [dyadic_mass](PrimeShiftTupleDyadic.lean) gives eventually
$|e_j|\le 2^{-j-2}$. Hence $c=\sum_{j\ge0}e_j$ exists absolutely.
All early errors are included in $c$. For sufficiently large $J$,

$$
S_J=D_J+c-\sum_{j\ge J}e_j,\qquad
|S_J-D_J-c|\le 2^{-J-1}.
$$

This is [offset_tail](PrimeShiftTupleSeries.lean). Starting the series
at $j=1$ simply subtracts $M_0$ from both $S_J$ and $c$. In particular,

$$
S_J\longrightarrow+\infty
\quad\Longleftrightarrow\quad
\forall N\ \exists p>N,\quad p,\ p+2\text{ prime}.
$$

If there is a largest twin start, $\Delta_j$ is eventually zero, so
$\sum M_j$ converges absolutely. If the starts are unbounded, $D_J$
increases without bound and the signed error converges. Thus there is
no third case where the signed partial sums merely oscillate.
We use convergence of finite sums to $+\infty$ in Lean. The totalized
real infinite-sum operator alone would not express this assertion.

## 2. One Mellin moment can detect a new start

For a finite upper endpoint $Y$ put $P_Y=\{p:p,p+2\text{ prime},\
p+2\le Y\}$. Define

$$
w_p=\frac1{p(p+2)},\quad r_p=\frac p{p+2},\quad
L_A(Y,k)=\Re\,\mathrm{zeroLag}\bigl(A,Y,n\mapsto w_n r_n^k\bigr).
$$

The last quantity is the lag-two Fourier coefficient of the two
ordinate waves in [PrimeShiftFourier](PrimeShiftFourier.lean), taken
with the indicated weight on the first wave. Here $A$ is the fixed
height constant in that construction. Its height and the reversible
pair height need not agree. Under RH we may fix $A>0$ so that, for
every sufficiently large $Y$ and **all** $k\ge0$,

$$
L_A(Y,k)=\Re\,\mathrm{response}_Y(-k)=
\sum_{p\in P_Y}w_p r_p^k.
$$

The equality with the response follows from
$r_p=\exp(-(\log(p+2)-\log p))$. The inverse Mellin rank identity gives

$$
\sum_{k\ge0}4(k+1)L_A(Y,k+1)=\operatorname{rank} C_Y
$$

since $4w_pr_p=(1-r_p)^2$. Inserting $Y=E_J$ recovers $S_J-c$
to within $2^{-J-1}$. See [cumulative_inversion](PrimeShiftTupleInversion.lean).

There is a finite alternative to summing the moments. Let

$$
q(Y)=2Y^2(1+\lfloor\log_2Y\rfloor),\qquad Y\ge1 .
$$

For all sufficiently large $Y$, uniformly in every integer $N\ge0$,

$$
L_A(Y,q(Y))>\tfrac12 r_N^{q(Y)}
\quad\Longleftrightarrow\quad
\exists p\in P_Y,\ p>N .
$$

**Upper estimate.** Set $U(n)=1/\max(n,2)$. For $n\ge2$,

$$
w_n\le U(n)-U(n+1).
$$

Thus $\sum_{p\in P_Y}w_p\le1/2-U(Y+1)$. If all starts are at most
$N$, monotonicity of $r_p$ gives the upper bound for every order.
This proves the [finite witness implication](PrimeShiftMomentWitness.lean).

**Lower estimate.** If $p>N$ and $p+2\le Y$, then
$N(p+2)\le Y^2$ and $2(p-N)\ge2$. Cross multiplication gives

$$
r_p\ge r_N(1+Y^{-2}),\qquad w_pY^2\ge1 .
$$

Bernoulli's inequality gives $(1+Y^{-2})^{Y^2}\ge2$, whence
$(1+Y^{-2})^{q(Y)}\ge Y^2$. This one summand is at least
$r_N^{q(Y)}$ and strictly positive, including when $N=0$.
This proves [single_order_iff](PrimeShiftMomentOrder.lean).

In particular take $N=2^j$ and $Y=2^{j+1}+2$. The two observations
use different waves but satisfy the exact eventual equivalence

$$
M_j>2^{-j-2}
\quad\Longleftrightarrow\quad
L_A(Y,q(Y))>\tfrac12 r_{2^j}^{q(Y)} .
$$

This is [mask_certificate](PrimeShiftTupleInversion.lean).
The strict threshold is tiny. This is an exact theorem and supplies no
floating-point accuracy guarantee. For fixed $N$, if there is a start
$p>N$, then $(r_N/r_p)^Y\to0$. Thus already the order $k=Y$ passes
eventually for this fixed $N$. The qualification “fixed” matters here.

## 3. Move the question to the boundary of a bounded transform

Counting many twins in one block may make a raw Mellin series grow
too quickly near zero. To ask only about occupied blocks, define
a bounded observation solely from $M_j$,

$$
A_j=(4\cdot2^j M_j^2)^j,\qquad
B_j=\frac{A_j}{1+A_j},\qquad b_j=\mathbf1_{\{\Delta_j>0\}} .
$$

Always $0\le B_j\le 1$. Eventually, an empty block gives
$4\cdot 2^j M_j^2\le 2^{-j-2}$, and a nonempty block gives
$M_j\ge1/2$, hence $4\cdot2^j M_j^2\ge2^j$. In both cases,

$$
|B_j-b_j|\le 2^{-j^2}.
$$

Consequently, under RH, $\sum_j(B_j-b_j)R^j$ converges absolutely for
every real $R$. For each $R\ge1$, the series $\sum_j B_j R^j$
converges exactly when there are only finitely many twin starts.
See [all_radii and weighted_summable_iff](PrimeShiftTupleOccupancy.lean).
The strong error bound belongs to the bounded observations, not to
the original $M_j$.

For $\sigma>0$ let $r=2^{-\sigma}$ and set

$$
\Phi(\sigma)=\sum_j B_j r^j,\quad
\mathcal E(\sigma)=\sum_j B_j^2 r^j,\quad
\mathcal L(\sigma)=\sum_j B_j(1-B_j) r^j.
$$

All three series converge absolutely. On the circle of period one define

$$
W_{\sigma,J}(x)=\sum_{j<J}B_j r^{j/2}e^{2\pi ijx}.
$$

Taking the zeroth Fourier coefficient of the squared modulus gives

$$
\widehat{|W_{\sigma,J}|^2}(0)=\sum_{j<J}B_j^2 r^j
\longrightarrow\mathcal E(\sigma).
$$

The exact splitting and the uniform bound are

$$
\Phi(\sigma)=\mathcal E(\sigma)+\mathcal L(\sigma),\qquad
0\le\mathcal L(\sigma)\le\sum_j B_j(1-B_j)<\infty,
$$

since $B_j(1-B_j)\le|B_j-b_j|$. If $\sum B_j$ diverges, any fixed
height is exceeded by a finite partial sum. That same finite sum
exceeds the height for all sufficiently small positive damping by
continuity. Conversely, a summable sequence bounds the observations
at every positive damping. The result is

$$
\mathcal E(\sigma)\xrightarrow[\sigma\downarrow0]{}+\infty
\ \Longleftrightarrow\
\Phi(\sigma)\xrightarrow[\sigma\downarrow0]{}+\infty
\ \Longleftrightarrow\
S_J\xrightarrow[J\to\infty]{}+\infty .
$$

See [energy_exact, energy_limit and energy_iff](PrimeShiftTupleAbel.lean).

## 4. What remains open

The estimates do not force unbounded energy at the boundary. If the
last twin start were finite, $B_j$ would eventually be at most
$2^{-j^2}$, consistent with every upper estimate above.
Dirichlet GRH supplies the progression grid in
[grid_divergence](PrimeShiftTupleInversion.lean). It makes divergence
equivalent to grid hits at arbitrarily large dyadic indices.
A proof that the actual signed grid statistic exceeds its threshold
on those indices is still missing. Neither recovery of the coefficients
nor positivity of the squared Fourier norm establishes that lower bound.
