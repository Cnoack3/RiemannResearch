# Integer samples and near-zero differences of the reversible energy

This note continues [the summation argument](PrimeShiftTupleSeries.md).
It proves tests for unbounded energy. The lower bound for the actual
primes remains open, including under RH and Dirichlet GRH.

## The observable

Use the reversible pair mass $M_j$ at $X=2^j$. It sums the polynomial
votes over prime anchors $X<p\le 2X$ with $p\equiv5\bmod 6$.
The inputs are the starting primes and the paired positive ordinates,
with all copies retained. Set

$$
A_j=(4\cdot 2^j M_j^2)^j,\qquad B_j=\frac{A_j}{1+A_j}.
$$

Let $b_j$ be the indicator of a twin start in $(2^j,2^{j+1}]$.
The earlier estimates give $0\le B_j\le1$ and, under RH, eventually
$|B_j-b_j|\le2^{-j^2}$. In particular $B_j-b_j\to0$. If there
are only finitely many twin pairs, then under RH

$$
C=\sum_{j\ge0}2^jB_j<\infty.
$$

The initial term uses the repository convention $A_0=1$. Its contribution
to the energy is the constant $1/4$. All positive differences annihilate
this term.

## The infinite wave

For $\sigma>0$ use Haar probability on $\mathbb R/\mathbb Z$ and set

$$
W_\sigma(x)=\sum_{j\ge0} B_j2^{-j\sigma/2}e^{2\pi ijx},\qquad
\mathcal E(\sigma)=\int |W_\sigma(x)|^2\,dx .
$$

The absolute value of each term is at most $2^{-j\sigma/2}$. At fixed
positive damping, the square of the sum of the majorants is an integrable
constant. Dominated convergence and Parseval on each finite section give

$$
\mathcal E(\sigma)=\sum_{j\ge0}B_j^2\,2^{-j\sigma}.
$$

This is [energy_eq](PrimeShiftInfiniteWave.lean). There is no
interchange of the infinite sum and the undamped boundary value here.

## A gap for the difference between two damping levels

Set $D(\sigma)=\mathcal E(\sigma)-\mathcal E(2\sigma)$.
Writing $q_j=2^{-j\sigma}$ gives the exact identities

$$
\begin{aligned}
D(\sigma)&=\sum_j B_j^2 q_j(1-q_j),\\
2D(\sigma)-D(2\sigma)&=\sum_j B_j^2 q_j(1-q_j)^2(q_j+2).
\end{aligned}
$$

Both expressions are nonnegative. In particular $D(\sigma)/\sigma$
increases weakly as $\sigma$ is successively halved.

At $\sigma=1/j$, $j\ge1$, the contribution from block $j$ gives

$$
D(1/j)\ge B_j^2/4.
$$

In the finite case, $1-e^{-u}\le u$ for $u\ge0$ gives
$D(\sigma)\le(\log 2)C\sigma$, since $jB_j^2\le2^jB_j$.
In the infinite case $B_j\to1$ along the occupied blocks, so
$D(1/j)>b$ for arbitrarily large $j$ for each $0<b<1/4$.

Under RH these two alternatives exhaust the possibilities. In particular,

$$
\mathcal E(\sigma)\to+\infty\quad(\sigma\downarrow0)
\quad\Longleftrightarrow\quad
\forall C_0\in\mathbb R,\ \forall\eta>0,\ \exists\,0<\sigma<\eta:
\ D(\sigma)>C_0\sigma .
$$

The reverse implication uses the arithmetic occupancy estimate.
The corresponding claim for a general sequence of nonnegative
coefficients would require extra hypotheses.
See [no_linear_bound_iff and drop_iff](PrimeShiftEnergyDrop.lean).

## Recovering the same test from positive integers only

Define finite differences by

$$
T_{0,n}=\mathcal E(n+1),\qquad
T_{m+1,n}=T_{m,n}-T_{m,n+1},\qquad
Z_k=2^kT_{2^k,0}.
$$

Every required energy is at an integer at least one. With $t_j=2^{-j}$
the exact inverse moment calculation gives

$$
T_{m,n}=\sum_{j\ge0} B_j^2 t_j^{n+1}(1-t_j)^m\ge0.
$$

Indeed, subtract the two absolutely convergent series at adjacent
indices and factor out $1-t_j$. This proves the formula by induction
without taking limits of high-order differences.

For $k\ge1$ the $j=k$ term yields

$$
Z_k\ge B_k^2(1-2^{-k})^{2^k}\ge B_k^2/4.
$$

The last bound follows by applying Bernoulli's inequality to the half
exponent and squaring. Conversely, for $0\le t\le1$,

$$
(mt)^2(1-t)^m\le4.
$$

To see this, use $(1+t/2)^2(1-t)\le1$ and
$mt\le2(1+t/2)^m$. Thus in the finite case $2^k Z_k\le4C$.
The result under RH is

$$
\forall b\in(0,1/4),\qquad
\left(Z_k>b\text{ for arbitrarily large }k\right)
\ \Longleftrightarrow\
\mathcal E(\sigma)\to+\infty\quad(\sigma\downarrow0).
$$

See [diff_sum and integer_samples_iff](PrimeShiftIntegerEnergy.lean).
The identities use exact arithmetic. Subtraction of high-order
differences can amplify measurement or floating-point error.

## A smaller Mellin order and a strict separation

For upper endpoint $Y$, let $P_Y=\{p:p,p+2\text{ prime},\ p+2\le Y\}$.
Put

$$
r_n=\frac{n}{n+2},\qquad w_n=\frac{1}{n(n+2)},\qquad
f_Y(n)=w_nr_n^{Y^2}\quad(n\ge3).
$$

The inverse Fourier readout $L_A(Y,k)$ of the ordinate waves in
[PrimeShiftFourier](PrimeShiftFourier.lean) is the weighted lag-two
coefficient with weight $w_n r_n^k$. Under RH, a fixed height
constant $A$ gives $L_A(Y,Y^2)=\sum_{p\in P_Y} f_Y(p)$ for every
sufficiently large $Y$. This also equals the real Mellin response at
$-Y^2$.

For $3\le n\le Y-3$,

$$
\frac{w_{n+1}}{w_n}\ge\frac35,\qquad
\frac{r_{n+1}}{r_n}=1+\frac{2}{n(n+3)}
\ge(1+Y^{-2})^2 .
$$

The second inequality uses $n(n+3)+1\le Y^2$.
Bernoulli's inequality gives $(1+Y^{-2})^{Y^2}\ge2$, so
$f_Y(n+1)\ge(12/5)f_Y(n)$. Consequently for $2\le N\le Y-3$,

$$
\sum_{n=3}^{N} f_Y(n)\le\frac57 f_Y(N+1).
$$

If a twin start exceeds $N$, its one summand is at least $f_Y(N+1)$.
If all starts are at most $N$, the whole response is at most
$(5/7)f_Y(N+1)$. This proves the uniform test

$$
L_A(Y,Y^2)>\tfrac34 f_Y(N+1)
\quad\Longleftrightarrow\quad
\exists p\in P_Y,\ p>N .
$$

The finite arithmetic proof is [quadratic_iff](PrimeShiftQuadraticMoment.lean).
The exponent is $Y^2$ in place of the earlier
$2Y^2(1+\lfloor\log_2Y\rfloor)$. The threshold also changes.

For $N=2^j$ and $Y=2^{j+1}+2$ the test agrees eventually with
$M_j>2^{-j-2}$. For any fixed $b<1/4$, a successful test at a
sufficiently late index implies $D(1/j)>b$.
Under RH and Dirichlet GRH the progression grid gives a further
equivalent condition via [moment_drop and energy_grid](PrimeShiftEnergyReadout.lean).

## Remaining lower bound

For example, it would suffice to show $Z_k>1/8$ infinitely often.
Alternatively one may rule out a local linear upper bound on $D$.
No proof here forces either property for the zeta ordinates.
The positive difference kernels preserve the occupied-block information.
When the occupied blocks stop, all the tails are compatible with the
strong decay estimates above.
