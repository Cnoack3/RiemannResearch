# The signed shift-two statistic from local Mellin data

Continuation of [the window argument](GramFredholmWindow.md), 26 December 2026.
We give an exact finite test, an elementary improvement using omitted local
factors, and a proof on paper that the needed one-prime comparisons follow
unconditionally from Bombieri–Vinogradov. The lower bound on the signed
two-prime residual remains open.

## 1. What is being counted

Take an integer $X>1$ and put $L=\log X$, $y=\lfloor\sqrt L\rfloor$,
$W=\prod_{p\le y}p$, $V=W/\varphi(W)$. Write

$$
w(n)=L\,1_{\mathbb P}(n),\qquad
g(n)=V\,1_{(n,W)=1},\qquad e=w-g,\qquad
C(a,b)=X^{-1}\sum_{X<n\le 2X} a(n)b(n+2).
$$

Set $R=C(e,e)$, $M_0=C(w,g)$, $M_2=C(g,w)$, $G=C(g,g)$,
$B=M_0+M_2-G$ and $N=\#\{X<n\le 2X:n,n+2\in\mathbb P\}$. All these
quantities depend on $X$. The sign and endpoint conventions give exactly

$$
R+B=\frac{L^2}{X}N.\tag{1}
$$

There is no smoothing or prime-power substitution in (1). The anchor
$2X$ is included and the shifted test goes up to $2X+2$. In the repository
the tuple is $\{1,3\}$ with the same anchors after translation. The prime
test in (1) is for actual primes. No simplicity assumption enters.

## 2. Exact local inversion

For distinct positive integer nodes $j$ and any center $c>0$ use
$\xi_j=c\log(j/c)$, $\phi_j(t)=\exp(2\pi i t\xi_j)$ on $[-1/2,1/2]$.
Writing $S_0(u)=\sin(\pi u)/(\pi u)$ with $S_0(0)=1$, the row
$U_a=\sum_j a_j\phi_j$ gives the probes

$$
z_i=\int_{-1/2}^{1/2}\overline{\phi_i(t)}U_a(t)\,dt
=\sum_j H_{ij}a_j,\qquad H_{ij}=S_0(\xi_j-\xi_i).
$$

The integral follows by direct integration, including the constant case.
A null vector for $H$ has a continuous row of squared norm zero, hence a
row vanishing on the interval. Differentiating at zero for orders $0$
through $d-1$ on $d$ nodes gives a Vandermonde system with distinct
frequencies. Thus $H^{-1}z=a$, also for signed or complex data.
The Lean proof uses the existing nonsingularity theorem for sine samples.

For $|j-c|\le r$ the mean value theorem gives
$\xi_j-\xi_i=c(j-i)/u$ for $u$ between $i$ and $j$ when $i\ne j$.
Subtract the integer $j-i$ inside the sine and use its Lipschitz bound.
Then $|H_{ij}|\le |1-u/c|\le r/c$. With $q=(d-1)r/c$,

$$
\|z-a\|_\infty\le q\|a\|_\infty,\qquad
(1-q)\|a\|_\infty\le\|z\|_\infty .
$$

The second estimate gives the inverse bound for $q<1$. It applies to
errors by linearity. Exact invertibility holds without this inequality.

Use width $M=m+3$, $0\le m\le X$. For each anchor $n$ use every
$r'=0,\ldots,m$ and the $M$ consecutive nodes starting at $n-r'$ with
center $c=n-r'+(m+2)/2$. They are positive. Set the coefficients outside
$(X,2X+2]$ to zero. This uses a full padded matrix at a boundary. The
smaller restricted matrix and the padded one give the same retained
coefficients by exact inversion. Their inverses as matrices differ.
The two readouts at indices $r'$ and $r'+2$ recover $a(n),b(n+2)$.
Averaging the product over $m+1=M-2$ displacements and then over the $X$
anchors gives $C(a,b)$. This counts exactly the windows containing both
nodes. Taking $a=b=e$ recovers $R$ using the prime row and a known wheel
row. For $M=o(\sqrt X)$ the bound above gives $q=O(M^2/X)=o(1)$.

Consequently the strict inequality $R>-B$ holds on arbitrarily large
blocks if and only if there are infinitely many twins. If a computed
value $z$ has certified $|z-R|<L^2/(2X)$ then $z+B>L^2/(2X)$ is
equivalent to $N>0$. This statement requires the exact $B$. For an
approximate baseline the combined error must satisfy the same strict
tolerance. An asymptotic error of order $1/L$ cannot decide one pair.

## 3. The one-prime comparisons

For $y\ge 2$ define the head and the limit

$$
S_y=2\prod_{2<p\le y}\left(1-\frac{1}{(p-1)^2}\right),\qquad
S=2\prod_{p>2}\left(1-\frac{1}{(p-1)^2}\right)=2C_2>0 .
$$

The product converges to a positive limit because the losses are summable
and each odd-prime factor is positive. There are $A=\prod_{p\le y}(p-\nu_p)$
admissible classes mod $W$, with $\nu_2=1$ and $\nu_p=2$ otherwise.
Consequently $V^2 A/W=S_y$. Each class contains $X/W+O(1)$ anchors, so
$G=S_y+O(V^2 W/X)$. We will use $W\le y^y=X^{o(1)}$ and
$V\le\prod_{k=2}^y k/(k-1)=y$.

### Uniform estimates on individual classes under GRH

The Lean CRT coordinate is $b_p=n+3\bmod p$. Good coordinates avoid 1
and 3. If either site fails its coprimality test, the mixed summand
$w(n)g(n+2)+g(n)w(n+2)-g(n)g(n+2)$ vanishes, since a prime larger than $y$
is coprime to $W$. On a good cell it equals
$Vw(n)+Vw(n+2)-V^2$. This gives the exact CRT formula in
`term_exact`. Let $D=XV^2/W=XV/\varphi(W)$. For each offset $j=0,2$,
the one-prime sum on a good cell is

$$
V\sum_{n\text{ in cell}} w(n+j)
=D J_j+O(V L^2\sqrt X),\qquad
J_j=\frac{L}{X}\int_{X+j}^{2X+j}\frac{dt}{\log t}.
$$

Here the GRH prime number theorem for progressions is used with the
reduced residue at the shifted site. The error divided by $D$ is
$X^{-1/2+o(1)}$. The all-integer sum is $D+O(V^2)$.
Since $1-\log(2+2/X)/L\le J_j\le1$ and $\log 2<1$, both prime sums are
at least $(1-1/L)D$ eventually and the all-integer sum is at most
$(1+1/L)D$. These are the three bounds in `CellBounds`.
They give $LB\ge(L-3)S_y$.

### Unconditional estimates after summing over cells

Here is a separate paper proof using the classical Bombieri–Vinogradov
theorem. In each mixed sum, the prime variable is odd. Its neighbor is
therefore odd as well. Set $P=W/2$. For $j=0,2$ write $a_0=-2$,
$a_2=2$. By inclusion–exclusion,

$$
M_j=\frac{LV}{X}\sum_{d\mid P}\mu(d)
 \{\pi(2X+j;d,a_j)-\pi(X+j;d,a_j)\}.\tag{2}
$$

Every residue is a unit because $d$ is odd. The class modulo 1 includes
all integers. The two signs come from sieving $p+2$ and $p-2$ respectively.

For every fixed $A_0>0$, and for $X\le t\le 3X$, Bombieri–Vinogradov
bounds the sum over $d\mid P$ of the maximum reduced-class error in
$\psi(t;d,a)-t/\varphi(d)$ by $O_{A_0}(X/L^{A_0})$. Indeed all divisors
are at most $W=X^{o(1)}$, eventually in the permitted range for every
such $t$. Uniformity of the bound in $t$ suffices. We do not take a sum
of suprema over $t$. Removing prime powers costs at most
$O(W\sqrt X L^2)$ in total, by counting bases and exponents. On an
interval $(u,v]\subset[X,3X]$ the error in passing from the Chebyshev
prime sum to the corresponding prime count with main term
$\int_u^v dt/(\varphi(d)\log t)$ is

$$
\frac{E_d(v)}{\log v}-\frac{E_d(u)}{\log u}
+\int_u^v \frac{E_d(t)}{t\log^2 t}\,dt,\qquad
E_d(t)=\vartheta(t;d,a_j)-t/\varphi(d).
$$

Sum absolute values and bring the finite sum inside the integral.
The bound survives multiplication by $LV/X$ with arbitrarily many log
powers left by taking $A_0$ sufficiently large. Finally

$$
V\sum_{d\mid P}\frac{\mu(d)}{\varphi(d)}
=V\prod_{2<p\le y}\left(1-\frac1{p-1}\right)=S_y .
$$

Thus for any fixed $A_1>0$ we have
$M_j=S_yJ_j+O_{A_1}(L^{-A_1})$. Both $|M_j-S_y|$ and $|G-S_y|$ are
eventually at most $2/L$, by $S_y\le2$ and $\log 2<1$. These are exactly
the three inequalities in `Aggregate`. In particular

$$
|B-S_y|\le 6/L,\qquad B\longrightarrow S .\tag{3}
$$

This use of Bombieri–Vinogradov is a paper argument. It makes no assertion
about primes at two specified sites simultaneously. Equation (1) and (3)
give the equivalence of the dyadic Hardy–Littlewood prediction and
$R\to0$. Partial summation is only used for (2). For the usual cumulative
prime-pair count, the dyadic asymptotic gives the same constant by summing
dyadic blocks above $\sqrt x$, with rounding errors $O(\log x)$. Indeed
the normalized block contributions for each fixed depth tend to the
geometric weights $S/2^k$ for $k\ge1$ and are bounded by a constant times
$2^{-k}$ there. The lower remainder is $O(\sqrt x)$. Conversely subtract
the cumulative estimates at $X$ and $2X$.

### A limitation of one-prime data

On a good cell of $d$ anchors let $A,B'$ be the indices with a prime at
the first and second site, respectively. Set $a=|A|$, $b=|B'|$ and
$k=|A\cap B'|$. The cell contribution to $XR$ is exactly

$
L^2 k-LV(a+b)+dV^2 .
$

If $a+b\le d$, taking $A=[0,a)$ and $B'=[a,a+b)$ gives zero overlap.
Taking $B'=[0,b)$ gives overlap $\min(a,b)$ with the very same marginals.
All intervals here denote sets of integer indices. Consequently even
exact cell counts need additional information about the placements.

There is also a simultaneous version for this wheel, on paper. Under the
one-prime GRH bound above, every reduced residue class contains
$O(X/(\varphi(W)L))=o(X/W)$ primes in $(X,2X+2]$, uniformly.
Keep the actual four boundary indicators at $X+1,X+2,2X+1,2X+2$.
In the remaining interior, preserve the exact count in each class mod
$W$ but place all marks congruent to 2 mod 3 in the interval
$(1.2X,1.4X)$, and all marks congruent to 1 mod 3 in
$(1.6X,1.8X)$. Each of these intervals contains $0.2X/W+O(1)$ sites
per class, so this placement exists for all sufficiently large $X$.
All marks avoid the small primes and a gap-two pair would have to go
from residue 2 to residue 1 mod 3. Two interior marks cannot do so at
distance two. The boundary strips are disjoint from the interior marks
by more than two and each strip has diameter one. The new mask thus has
zero pairs, with both sets of one-prime cell counts and $B$ unchanged.
This construction concerns synthetic masks on a single block. It does
not preserve all finer progressions or the original Mellin rows. It
explains exactly why the marginal comparison alone cannot prove a sign.

## 4. What sign would suffice

Let $\Delta=S_y-S$. For $p\in(y,2y]$ and $y\ge2$, the loss in the
$p$-factor is at least $1/(4L)$. Each reciprocal factor is at least
$1+1/(4L)$. Multiplying and using positivity for the other primes gives

$$
4L\Delta\ \ge\ S(\pi(2y)-\pi(y)).
$$

The PNT implies $L\Delta\to+\infty$. This weaker estimate suffices for
the formal implication. If some fixed $\eta>0$, $C\in\mathbb R$ satisfy

$$
L\{R+S+(1-\eta)\Delta\}\ \ge\ -C
\quad\text{for arbitrarily large integer }X,\tag{4}
$$

then (1) and (3) give, on those blocks,

$$
\frac{L^3}{X}N\ge\eta L\Delta-C-6 .
$$

In particular $R\ge -S-C/L$ on arbitrarily large blocks suffices
($\eta=1$). If $N=0$ then $L(R+S)\le 6-L\Delta$. The unscaled statement
$\limsup R\ge-S$ already follows from $N\ge0$ and $B\to S$, so it
cannot distinguish these alternatives by this argument.

### Sharper asymptotics on paper

Partial summation and the PNT give

$$
\sum_{p>y}p^{-2}=-\frac{\pi(y)}{y^2}
+2\int_y^\infty\pi(t)t^{-3}\,dt\sim\frac1{y\log y}.
$$

The integral with $\pi(t)$ replaced by $t/\log t$ is asymptotic to
$1/(y\log y)$ before its factor 2, by integration by parts. The relative
PNT error is uniformly small on the tail. Changing $p$ to $p-1$ in the
sum costs $O(y^{-2})$. Expanding the logarithm of $S_y/S$ adds
$O(\sum_{p>y}p^{-4})$. Hence $\Delta\sim S/(y\log y)$ and
$\sqrt L\log L\,\Delta\to 2S$. In particular

$$
\limsup_{X\to\infty}\sqrt L\log L\,(R+S)>-2S
$$

is sufficient for infinitely many twins. Finitely many twins would give
the limit $-2S$. Equality of that limit is compatible with the scale of
isolated hits in (1). The above sufficient conditions demand more than
mere infinitude.

One can retain still finer corrections without touching two-prime
cancellation. Put $\mu_k=\int_1^2(\log u)^kdu$, so
$\mu_1=2\log 2-1$ and $\mu_2=2(\log 2-1)^2>0$. The shifted interval
differs by $O(1/X)$ in $J_j$. Expanding $1/(1+\log u/L)$ uniformly gives

$$
B=S_y(1-2\mu_1/L+2\mu_2/L^2)+O(L^{-3}).
$$

Thus even $R\ge -S_y(1-2\mu_1/L)$ on arbitrarily large blocks suffices,
giving $N\ge(2\mu_2 S+o(1))X/L^4$ there. Any fixed even order can play
the role of order two by keeping the expansion up to the preceding odd
order. None of these asymptotic comparisons establishes the required
lower bound on $R$.

## 5. A local test with constant separation

Use the normalized moving residual $F(t)=tR_t/(\log t)^2$,
$I(n)=1_{\mathbb P}(n)$ and $b_t(n)=g_t(n)/\log t$. Let
$u(n)=h\,1_{(n,W_y)=1}$ be a common reference for two neighboring blocks,
$W_y=\prod_{p\le y}p$, $0\le h\le 1/4$, $3\le y\le X$.
Write $r=I-u$ and $P(t)=\sum_{t<n\le2t}r(n)r(n+2)$.
For $t=X,X+1$ one has $P(t)=F(t)+Q(t)$ where the correction is exactly

$$
Q(t)=\sum_{t<n\le2t}
\big[(b_t(n)-u(n))I(n+2)+(b_t(n+2)-u(n+2))I(n)
 +u(n)u(n+2)-b_t(n)b_t(n+2)\big].
$$

Only one prime indicator appears per summand after distributing this
expression. It works across every cutoff jump. For $X\equiv2\bmod3$,
put $f(n)=r(n)r(n+2)$. Subtracting the sums gives

$$
P(X+1)-P(X)=f(2X+1)+f(2X+2)-f(X+1)=f(2X+1).
$$

The last two arguments are respectively divisible by 2 and 3 and exceed
$y$. Likewise, $P(2X)-P(2X+1)=f(2X+1)$, since $4X+1$ is divisible by
3 and $4X+2$ by 2. At a twin the answer is $(1-h)^2\ge9/16$.
Else it is one of $0,-h(1-h),h^2$, all at most $1/16$. Thus an absolute
error strictly below $1/16$ leaves the threshold $1/2$ exact. Every twin
starter $p>3$ has $p\equiv5\bmod6$, hence is $2X+1$ for one such $X$.
In particular $y=3$, $h=1/4$ give a fixed reference in the equivalence.

### Dispensing with the correction

There is even a test using only two values of $F$ and a cutoff comparison.
Take $\log X\ge16$ and $X\equiv2\bmod3$. If $y(X+1)=y(X)$ take
$D=F(X+1)-F(X)$. Otherwise take $D=F(2X)-F(2X+1)$.
In the latter case the second pair shares a cutoff, as the two disjoint
log intervals in question lie inside an interval of length at most
$\log 3$ and cannot both contain distinct integer squares of size at
least 16. Put $t=X$ or $2X$ accordingly, let $y=y(t)$ and freeze
$h=V_y/\log t\le1/\sqrt{\log t}\le1/4$. Here $y\le X$.
For $t+1$ the true coefficient differs by at most

$$
V_y\frac{\log(1+1/t)}{\log t\log(t+1)}
\le \frac{1}{t(\log t)^{3/2}}.
$$

Each masked value has absolute value at most one. Changing both factors
in each of $t+1$ products therefore changes the sum by at most
$2(1+1/t)/(\log t)^{3/2}<1/16$. The preceding boundary identity gives

$$
D>1/2 \quad\Longleftrightarrow\quad 2X+1,\ 2X+3\text{ are both prime}.\tag{5}
$$

The Lean theorem `raw_test` takes $y(X)\ge6$ and $X>1$, with
$m(t)\le t$ for all $t\ge X$. These conditions hold eventually for every
width schedule used in `raw_iff`. The displayed proof on paper uses
the slightly earlier cutoff $\log X\ge16$.

The normalization matters. An $o(1)$ error for $R_t$ need not be
$o(1)$ after multiplication by $t/\log^2 t$. Equation (5) isolates the
individual prime-pair indicator. Its infinitely many crossings are precisely
what must be proved. A limit for the underlying Gram entries does not
supply the required accuracy.

On paper this gives a dichotomy. On this residue class the difference
between $D_X$ and the twin indicator is bounded by
$2/\sqrt L+2(1+1/X)/L^{3/2}$, using the possible frozen values and the
drift bound. The upper limit of $D_X$ on the class is therefore 1 if
there are infinitely many twins and 0 otherwise. Any positive upper limit
would suffice. This removes the need for positive density, while retaining
the pointwise precision requirement.

## 6. Why a GUE detour still needs arithmetic input

The argument gives no deduction of full GUE from RH, Dirichlet GRH
and simplicity. A sufficient point-process comparison
for GUE would be convergence of the actual unfolded-zero Laplace
functionals for every nonnegative continuous compactly supported test
function to the sine-process Fredholm determinant. Controlling the model
kernel does not bound the difference from those actual functionals.

Rodgers, Theorem 1.7, derives a local ratios limit for real shifts from
GUE in a setting assuming RH. Gou, Wang and Xu, Proposition A.2, derive a
fixed-shift von Mangoldt asymptotic from RH and their separate Hypothesis
2.4. The latter requires the arithmetic main term, an unnormalized
$o(Q)$ error, fixed complex disks in the numerator variables and
uniformity in the denominator shifts up to imaginary parts of size
$A\log Q$ for each fixed $A$. Even a holomorphic uniform error bound
on disks of radius $1/\log Q$ gives, by two Cauchy estimates, a mixed
derivative bound with a possible factor $(\log Q)^2$. A local limit on
real shifts provides still less such control. The fixed-shift theorem
cannot be invoked here on the basis of the local limit. No ratios
conjecture is used in equations (1) through (5).

## 7. Formal scope and sources

| Lean module | Content |
| --- | --- |
| [LocalGram](../RH/LocalGram.lean) | The band integral, matrix of probes and exact readout |
| [LocalGramBounds](../RH/LocalGramBounds.lean) | Entry, probe and inverse estimates |
| [MellinTwinResidual](MellinTwinResidual.lean) | Exact padded window average, signed identity, half-unit test, infinitude and conditional Hardy–Littlewood equivalences |
| [TwinEulerSurplus](TwinEulerSurplus.lean) | Finite product loss and divergence of the log-scaled head surplus by the PNT |
| [MellinWheelCrossing](MellinWheelCrossing.lean) | CRT formula, sparse cell placements, comparison providers, finite count gain, empty-block bound, implication from (4) and conditional equivalence for the actual wheel |
| [MellinAdjacent](MellinAdjacent.lean) | Both boundary identities, robust one-pair test and the exact corrected moving-wheel equivalence |
| [MellinRawSignal](MellinRawSignal.lean) | Bound on the wheel weight, cutoff switch, normalization drift, raw adjacent test and equivalence with infinitude |

The implications use ordinary Lean hypotheses. In particular,
`CellBounds`, `Aggregate`, and the frequently quantified signed estimate
are visible in the statements that use them. The analytic supply of
the first two, the sharp asymptotic expansions and the cumulative
passage are paper proofs here. Infinitely many crossings,
(4), the Hardy–Littlewood residual limit and the actual GUE comparison
remain unproved. Wolfram Language was used for symbolic cross-checks of
the three-node inverse, nonzero-frequency integral, signed expansion,
factor loss and logarithmic coefficient. These checks play no role in
Lean proofs.

* K. S. Kedlaya, [The Bombieri–Vinogradov theorem, statement](https://kskedlaya.org/18.785/bombieri.pdf), Theorem 1.
* A.-M. Ernvall-Hytönen and N. Palojärvi, [Explicit bound for the number of primes in arithmetic progressions assuming the Generalized Riemann Hypothesis](https://arxiv.org/abs/2003.01925).
* B. Rodgers, [Tail bounds for counts of zeros and eigenvalues, and an application to ratios](https://arxiv.org/abs/1502.05658), Theorem 1.7.
* H. Gou, V. Y. Wang and M. W. Xu, [Landau's problems through ratios of L-functions](https://arxiv.org/abs/2611.18825), preprint, Hypothesis 2.4 and Proposition A.2.
