# Mellin limits, Fourier coefficients and a fixed prime test for simplicity

## Conditional research reduction

The arithmetic input in this note is the finite localized second von
Mangoldt sum from the [Mellin expansion](THEOREM_CATALOG_QUADRATIC_SELBERG_20261226.md).
All zeta applications below take RH as a hypothesis except where stated.
The calculations do not require Dirichlet GRH.

| Obligation | Status |
| --- | --- |
| RH | Open assumption |
| Localized expansion for the actual zeta function | Proved from RH in [Expansion](Analysis/QuadraticSelbergExpansion.lean) |
| Existence of the moment and Fourier limits below | Proved from RH |
| Vanishing of the fixed prime sine averages along the required subsequences | **Open** under RH and GRH |
| Localized inequality and simplicity | Equivalent to the preceding vanishing under RH. **Open** |

### Arithmetic normalization

Let $L=\log 2$, $X=2^j$ and $Y=\log X$ for $j\ge1$. Use Dirichlet
convolution and Euler's constant $\gamma_E$. Set $R_0=0$ and

$$
\begin{aligned}
\Lambda_2(n)&=\Lambda(n)\log n+(\Lambda*\Lambda)(n),\\
w_X(n)&=\max\{0,\min\{2-X/n,2X/n-1\}\},\\
R_j&=\frac{\sum_{1\le n\le 2X}w_X(n)\Lambda_2(n)
       -2XL(Y-\gamma_E+3L/2-1)}{\sqrt X\,Y}.
\end{aligned}
$$

For each distinct nontrivial zero $\rho$ of either sign let
$\gamma=\Im\rho$, $\theta_\rho=\gamma L$ and $m_\rho$ be its order.
Write

$$
W_\gamma=\frac{3-2\sqrt2\cos(\gamma L)}{1/4+\gamma^2},
\qquad q_\rho=m_\rho(m_\rho-1)W_\gamma .
$$

The multiplier is strictly positive. The series of charges converges.
Under RH the localized expansion gives

$$
R_j=\sum_\rho q_\rho\cos(j\theta_\rho)+o(1).
$$

### Recovering a pole and accounting for sampling

Without RH, [Radial](Analysis/QuadraticSelbergRadial.lean) proves at
each nontrivial zero

$$
\lim_{a\downarrow0}a^2\frac{\zeta''(\rho+a)}{\zeta(\rho+a)}
   =m_\rho(m_\rho-1).
$$

The real part of the left-hand expression is at most one at arbitrarily
small positive displacements exactly when the zero is simple. Multiplying
the limit by $W_\gamma$ gives $q_\rho$.

Let $[u]$ equal one for $u\in2\pi\mathbb Z$ and zero otherwise.
Write $\langle f\rangle_M=(M+1)^{-1}\sum_{j=0}^{M}f_j$. Then

$$
\begin{aligned}
A(\theta,\phi)&=\tfrac12\big([\theta-\phi]+[\theta+\phi]\big),\\
C(\phi)&=\lim_{M\to\infty}\langle R_j\cos(j\phi)\rangle_M
  =\sum_\rho q_\rho A(\theta_\rho,\phi),\\
E&=\lim_{M\to\infty}\langle R_j^2\rangle_M
  =\sum_\rho q_\rho C(\theta_\rho).
\end{aligned}
$$

[Harmonic](Analysis/QuadraticSelbergHarmonic.lean) uses geometric
means of unit complex powers and the cosine product identity. Absolute
summability justifies taking the limit through the series.
[Parseval](Analysis/QuadraticSelbergParseval.lean) takes this step a
second time. The formula counts both matches at phase zero and phase
$\pi$. All terms are nonnegative, including contributions from any
other zeros with the same or opposite phase modulo $2\pi$.

[Rigidity](Analysis/QuadraticSelbergRigidity.lean) gives

$$
C(\theta_\rho)\ge q_\rho/2,\qquad E\ge q_\rho^2/2 .
$$

Consequently a multiple zero at ordinate $\gamma$ forces
$C(\theta_\rho)\ge W_\gamma$ and positive mean square. It suffices
to bound each individual harmonic from above by arbitrarily small
positive tolerances on arbitrarily long prefixes, with different
prefixes allowed for different frequencies.

### Uniform obstruction on translated blocks

[Blocks](Analysis/QuadraticSelbergBlocks.lean) permits any sequence
of starting indices $J=J(M)$, retaining the absolute phase
$\cos((J+j)\phi)$ in the harmonic. The geometric-mean estimate is
uniform in this translation. The average of the absolute error
also tends to zero uniformly because only finitely many early terms
can exceed a fixed positive tolerance.

If $q_\rho>0$, [Samples](Analysis/QuadraticSelbergSamples.lean) proves
for all sufficiently large $M$ and **every** $J\ge0$

$$
\frac1{M+1}\sum_{j=0}^{M}\max(R_{J+j},0)\ \ge\ q_\rho/5.
$$

Indeed $2\max(x,0)\ge x(1+\cos u)$, and the corresponding two
harmonics have limiting sum $C(0)+C(\theta_\rho)\ge q_\rho/2$.
Thus a single sequence of arbitrarily long blocks with vanishing
positive-part means suffices, even if their starting indices grow
arbitrarily fast.

### Prime logarithms and weak limits

For $p$ prime form the complex and real averages

$$
F_M(\log p)=\left\langle R_j e^{i(\log p)R_j}\right\rangle_M,\qquad
S_M(p)=\Im F_M(\log p)
=\left\langle R_j\sin((\log p)R_j)\right\rangle_M .
$$

Here the exponent uses the arithmetic value $R_j$ itself.
This is a nonlinear function of the localized second von Mangoldt sum.

The expansion bounds $|R_j|$ by a constant $B$.
[Empirical](Analysis/QuadraticSelbergEmpirical.lean) takes one weakly
convergent subsequence of the empirical probability measures on
$[-B,B]$. For the limit $\mu$, the second moment is $E$, and the
complex averages along this subsequence converge to the values of

$$
F(z)=\int x e^{izx}\,d\mu(x).
$$

[PrimeRigidity](Analysis/QuadraticSelbergPrimeRigidity.lean) proves
that $F(\log p)=0$ at all primes forces the coordinate to vanish
$\mu$-almost everywhere. Compact support gives an entire function of
exponential type. The logarithms of primes are a uniqueness set by
[OrdinateMellinRigidity](RH/OrdinateMellinRigidity.lean), and
[WeightedDensityFourierUniqueness](RH/WeightedDensityFourierUniqueness.lean)
then applies to the density $x$. Thus $E=0$.

One version, `PrimeCap`, requires that for each natural $n$ there be
a common $M\ge n$ with $|F_M(\log p)|\le1/(n+1)$ for all primes
$p\le n$. The theorem `prime_iff_localized` proves its equivalence
to the localized inequality under RH.

### Independent subsequences and a single real component

[Moments](Analysis/QuadraticSelbergMoments.lean) proves convergence of
all power moments, including modulated moments. For degree $k$ let the
limit of $\langle R_j^k\cos(j\phi)\rangle_M$ be $C_k(\phi)$.
The recursion is

$$
C_0(\phi)=[\phi],\quad
C_{k+1}(\phi)=\tfrac12\sum_\rho q_\rho
   \left(C_k(\phi-\theta_\rho)+C_k(\phi+\theta_\rho)\right).
$$

[Response](Analysis/QuadraticSelbergResponse.lean) expands the
exponential and uses the summable majorant
$B(|\log p| B)^k/k!$. Therefore $F_M(\log p)$ converges along
the full sequence for every fixed prime. Any subsequence giving
zero imaginary part in the limit determines that component for
the common empirical limit.

[Sine](Analysis/QuadraticSelbergSine.lean) applies prime uniqueness
to $\mu$ plus its reflection. At real frequency $t$ the new transform
is $F(t)-\overline{F(t)}=2i\Im F(t)$. Its second moment is $2E$.
It follows that the imaginary components alone suffice.

[FixedPrime](Analysis/QuadraticSelbergFixedPrime.lean) proves that,
under RH, the following conditions are equivalent.

* `SineCap` — for every fixed prime $p$ and every $\epsilon>0$, there
  are arbitrarily large $M$ for which $|S_M(p)|\le\epsilon$.
* `DilationCap residual 0` — for every $\epsilon>0$ and natural
  $H,J$, some $k>J$ has $R_{kr}\le\epsilon$ for every $1\le r\le H$.
* For arbitrarily large heights $T$ with $N(T)>0$ the boundary sum
  of squared multiplicities is strictly below $N(T)+2$.
* All nontrivial zeros of the Riemann zeta function are simple.

In particular `fixed_sine_obstruction` says that a single multiple
zero forces **one fixed prime** $p$ and a fixed $\delta>0$ such that
$|S_M(p)|>\delta$ for all sufficiently large $M$.

### How sparse can the samples be?

Extend $S_M(p)$ to integers $p\ge2$ by the same formula. Define

$
\mathcal V=\{n\ge2:\ \liminf_{M\to\infty}|S_M(n)|=0\}.
$

[Jensen](Analysis/QuadraticSelbergJensen.lean) and
[Sparse](Analysis/QuadraticSelbergSparse.lean) give a dichotomy.

* With simplicity, $R_j\to0$ and every integer $n\ge2$ belongs to $\mathcal V$.
* A single multiple zero implies there exist $C,H>0$ such that, for
  every $N\ge2$ and every finite $S\subseteq\mathcal V\cap[2,N]$,

$
|S|\le C(H+\log N).
$

Indeed the reflected transform $F(z)-F(-z)$ is entire of exponential
type. If $E>0$ it cannot vanish identically by the prime sine
criterion. Jensen's bound limits its distinct positive real zeros up
to $T$ by $C(H+T)$. The integer logarithms in question are distinct
positive zeros up to $T=\log N$. Thus apart from at most logarithmically
many exceptions up to $N$, each integer would give a nonzero limiting
sine average. The conclusion applies in particular to primes, with no
uniform lower bound on their nonzero values claimed.

The theorem `manySmall_iff_localized` shows it suffices to prove that
for every $A>0$ some $N\ge2$ admits more than $A(1+\log N)$ distinct
members of $\mathcal V$ up to $N$. Their cutoffs may be chosen
independently. This weaker sampling requirement is also **open**.

### Remaining arithmetic question

Rigidity determines the consequence of vanishing. Convergence of the
prime averages alone does not determine their values. A proof of
`SineCap` from RH and GRH would complete this approach. The prime
logarithms in the argument are sampling frequencies for the residual,
and no bound for Dirichlet characters has been substituted for this
missing estimate.
