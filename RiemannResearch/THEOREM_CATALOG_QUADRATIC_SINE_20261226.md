# The prime two and a continuation criterion for simplicity

## Conditional research reduction

Assume the Riemann hypothesis for the Riemann zeta function. The results
here concern the actual localized second von Mangoldt sum. No hypothesis
on Dirichlet characters, zero spacings or independence of ordinates is
used. The fixed-prime vanishing assertion remains **open**.

The main conclusions in [Vanishing](Analysis/QuadraticSelbergVanishing.lean),
[Two](Analysis/QuadraticSelbergTwo.lean) and
[PrimeDecay](Analysis/QuadraticSelbergPrimeDecay.lean) are as follows.

* The ordinary, unscaled frequency $\log 2$ detects every multiple zero.
  Its limiting sine average lies between $(2\log 2/\pi)E$ and $(\log 2)E$,
  where $E$ is the limiting mean square of the localized residual.
* An absolute bound $O(p^{-\delta})$ for **some**
  $\delta>0$ at all sufficiently large primes would imply zero at every
  fixed integer logarithm. There is no uniformity requirement on the
  convergence to the limiting samples.
* The normalized Abel average in the prime-power variable does vanish
  under RH alone. An explicit measure shows why this aggregate identity
  cannot on its own imply the desired pointwise result.

The namespace for the new results is
`RiemannResearch.Analysis.QuadraticSelbergWindow`.

## 1. Arithmetic normalization and the fixed-prime problem

Write $X=2^j$, $Y=\log X$, $L=\log 2$ and let $\gamma_E$ be Euler's
constant. With Dirichlet convolution, set $R_0=0$ and, for $j\ge1$,

$$
\begin{aligned}
\Lambda_2(n)&=\Lambda(n)\log n+(\Lambda*\Lambda)(n),\\
w_X(n)&=\max(0,\min(2-X/n,2X/n-1)),\\
R_j&=\frac{\sum_{1\le n\le2X}w_X(n)\Lambda_2(n)
        -2XL(Y-\gamma_E+3L/2-1)}{\sqrt X\,Y},\\
S_M(n)&=\frac1{M+1}\sum_{j=0}^M R_j\sin((\log n)R_j).
\end{aligned}
$$

Throughout, the index $n$ in $S_M(n)$ is held fixed when taking the
limit in $M$. Let $S(n)=\lim_{M\to\infty} S_M(n)$. The theorem
`tendsto_sineLimit` ensures the defining limit exists.

For the [Mellin expansion](THEOREM_CATALOG_QUADRATIC_SELBERG_20261226.md)
and [Fourier coefficients](THEOREM_CATALOG_QUADRATIC_RIGIDITY_20261226.md),
index the series by distinct nontrivial zeros $\rho$, including both
signs, and write $m=m_\rho$ for the analytic order and $\gamma=\Im\rho$.
Put

$$
w_\rho=\frac{m}{1/4+\gamma^2},\qquad
q_\rho=w_\rho(m-1)(3-2\sqrt2\cos(\gamma L)),\qquad Q=\sum_\rho q_\rho.
$$

The earlier checked theorems give

$$
R_j=\sum_\rho q_\rho\cos(j\gamma L)+o(1),\qquad
E=\lim_{M\to\infty}\frac{1}{M+1}\sum_{j=0}^M R_j^2
\ge \tfrac12q_\rho^2 \quad\text{for every }\rho .
$$

The series of charges converges absolutely. The exact mean square includes
all coincidences and reflections of phases modulo $2\pi$. Consequently
$E=0$ is equivalent to simplicity.

## 2. A bound for the complete spectrum

[Reciprocal](Analysis/QuadraticSelbergReciprocal.lean) gives the
all-sign reciprocal sum

$$
D=\sum_\rho w_\rho=2+\gamma_E-\log(4\pi)\le\frac{231}{5000}.
$$

[RealPeak](Analysis/QuadraticSelbergRealPeak.lean) and
[Multiplicity](Analysis/QuadraticSelbergMultiplicity.lean) use the
positive partial fractions of the logarithmic derivative of the completed
xi function. In the notation of [PrimeMultiplicity](Analysis/PrimeMultiplicity.lean),

$$
P(a,y)=a\,\Re\frac{\xi'}{\xi}\left(\tfrac12+a+iy\right)
=\sum_\rho m_\rho\frac{a^2}{a^2+(y-\gamma)^2},\qquad a>\tfrac12.
$$

At $a=3/2$, $y=\gamma$, the chosen root alone contributes $m$.
The real part of the archimedean and rational terms at $2+i\gamma$
is at most $3/4+(\Re\psi(1+i\gamma/2)+\gamma_E)/2$, where $\psi$
is the digamma function. The von Mangoldt series in absolute value
is bounded by its real-line sum at two, which is at most $3/4$ by
$P(3/2,0)\ge0$ and the same elementary constants. The digamma
series now yields

$$
m-1\le\frac54+\frac34\sum_{k=1}^\infty
   \frac{\gamma^2}{k(4k^2+\gamma^2)}.
$$

For a finite set of zeros multiply by $w_\rho$ and sum. The terms
$k=1,2$ cost at most $3D/2$ together. For $k\ge3$ take $a=2k-1/2$.
The real-line estimate $P(a,0)\le a H_{k-1}/2$ follows from the
integer digamma values and the sign of the real von Mangoldt series.
Here $H_n=\sum_{\ell=1}^{n}1/\ell$. Thus

$$
\sum_{\rho\in F} w_\rho\frac{\gamma^2}{k(4k^2+\gamma^2)}
\le\frac{P(a,0)}{k a^2}
\le\frac{3}{11}\frac{H_{k-1}}{k^2}.
$$

[HarmonicTail](Analysis/QuadraticSelbergHarmonicTail.lean) bounds every
partial sum of $\sum_{k\ge3}H_{k-1}/k^2$ by $5/4$, by telescoping
$(H_n+1)/n$. [Mass](Analysis/QuadraticSelbergMass.lean) first lets
the finite digamma prefix grow at fixed $F$, then takes the limit over
finite zero sets. Since $3+2\sqrt2<6$, the result is

$$
Q\le6\left(\frac{19}8D+\frac{45}{176}\right)<\frac{11}{5}.
$$

No height truncation, numerical zero list or separate bound on reciprocal
derivatives is needed.

## 3. A single unscaled prime

Since $Q\log 2<\pi/2$, eventually $|R_j|\log2\le\pi/2$. The chord
and tangent bounds on the first positive half of the sine arch give

$$
\frac{2\log2}{\pi}R_j^2\le R_j\sin(R_j\log2)\le(\log2)R_j^2.
$$

Taking means removes the finite initial segment. This gives
`two_response_bounds`. In particular, `two_lower_at_zero` gives

$$
S(2)\ge\frac{\log2}{\pi}q_\rho^2.
$$

If there is a repeated zero, $S(2)>0$. Conversely, if every zero is
simple, $R_j\to0$ and $S(n)=0$ for each fixed $n$.
[LowFrequency](Analysis/QuadraticSelbergLowFrequency.lean) also proves
the general first-interval estimate. In particular $Q\log3<\pi$ gives
the corresponding one-sided criterion at three.

Together the two equivalences give under RH

$$
S(2)\le0\quad\Longleftrightarrow\quad
\text{all nontrivial zeros are simple}
\quad\Longleftrightarrow\quad
\forall p\text{ prime},\ S(p)=0,
$$

The first is `simple_iff_two_nonpositive` and the second is `fixed_prime_vanishing_iff`.
The left-hand inequality is **open**. The estimate proved above is
a lower bound for $S(2)$.

## 4. An alternative via the prime samples at infinity

By [Signal](Analysis/QuadraticSelbergSignal.lean) there exists a probability
measure $\mu$ on a compact interval $[-B,B]$ such that, simultaneously,

$$
g(t)=\int x\sin(tx)\,d\mu(x),\quad
S(n)=g(\log n)\ (n\ge1),\quad
E=\int x^2\,d\mu(x).
$$

One empirical subsequence is enough because the fixed sample means and
second moment have full limits. This avoids assuming uniqueness of an
empirical subsequential limit.

For $\Re z>0$ consider

$$
D_g(z)=\sum_{n=1}^{\infty}\frac{\Lambda(n)g(\log n)}{n^{1+z}}.
$$

[PrimeAnalytic](Analysis/QuadraticSelbergPrimeAnalytic.lean) constructs
the analytic function $R$ on $\Re z>-1/2$ satisfying

$$
-\frac{\zeta'}{\zeta}(1+z)=R(z)+\frac1z \qquad(\Re z>0).
$$

[PairIntegral](Analysis/QuadraticSelbergPairIntegral.lean) treats
holomorphic dependence under the integral for the operator

$$
P_\mu h(z)=\int\frac{x}{2i}\big(h(z-ix)-h(z+ix)\big)\,d\mu(x).
$$

[PairSeries](Analysis/QuadraticSelbergPairSeries.lean) interchanges
the paired Dirichlet series and the integral by absolute domination.
[Separation](Analysis/QuadraticSelbergSeparation.lean) proves the identity

$$
D_g(z)=P_\mu R(z)+G(z),\qquad
G(z)=\int\frac{x^2}{z^2+x^2}\,d\mu(x).
$$

The first term is analytic on $\Re z>-1/2$. The term $G$ is even and
analytic outside the support segment on the imaginary axis. The proof
only needs analyticity and a uniform bound outside a sufficiently large
disk.

### Why continuation forces vanishing

Suppose $D_g$ continues holomorphically to $\Re z>-a$ for some $a>0$.
Subtracting $P_\mu R$ gives a continuation $F$ of $G$ to a half-plane
containing the imaginary axis. On the parts of this half-plane above
and below the disk, $F$ agrees with $G$ by the identity theorem.
In the strip common to $F(z)$ and $F(-z)$ this implies equality first
above the disk, then everywhere by analytic uniqueness. Reflection now
defines a bounded entire function. Liouville's theorem makes it constant.

[Reflection](Analysis/QuadraticSelbergReflection.lean) proves this
argument for a general even exterior transform.
[Cauchy](Analysis/QuadraticSelbergCauchy.lean) applies it to the pole
term. At the real arguments $1$ and $2$ equality gives

$$
0=G(1)-G(2)=\int\frac{3x^2}{(1+x^2)(4+x^2)}\,d\mu(x).
$$

The integrand is nonnegative and zero only at $x=0$. This proves $E=0$.

### Why power decay suffices

Assume $|S(p)|\le C p^{-\delta}$ for all sufficiently large primes,
where $C,\delta>0$. The prime terms converge absolutely when
$\Re z>-\delta$. Since $g$ is bounded, the terms at proper powers
converge absolutely when $\Re z>-1/2$.
[Sampling](Analysis/QuadraticSelbergSampling.lean) takes the smaller
width $\min(\delta,1/4)$ for a common open half-plane. The continuation
argument proves simplicity. Conversely, simplicity gives $S(n)=0$
for all $n$, which is stronger than the assumed estimate.

The contrapositive `repeated_exceeds_every_power` says that a single
multiple zero would force, for each $C,\delta>0$, arbitrarily large
primes $p$ satisfying $|S(p)|>C p^{-\delta}$.

## 5. What cancellation follows from RH alone?

At real $u\downarrow0$, the pole integral converges to
$\int \mathbf 1_{x\ne0}\,d\mu(x)$ by dominated convergence. The
regular term has a finite limit by analyticity.
[Abel](Analysis/QuadraticSelbergAbel.lean) and `abel_sineLimit` give

$$
\lim_{u\downarrow0}u\sum_{n\ge1}\frac{\Lambda(n)S(n)}{n^{1+u}}=0.
$$

The distinction between averaging over prime powers and taking the
limit for a fixed prime matters. For the comparison measure
$\mu=\delta_1$, the normalized Abel sum again tends to zero, while
$g(\log 2)=\sin(\log 2)>0$. This is `unit_signal_abel`. This
measure only tests the inference from aggregate cancellation.

## Proof obligations

| Statement | Status |
| --- | --- |
| Riemann hypothesis | Open hypothesis in the application theorems |
| Mellin expansion, mean-square formula, $Q<11/5$, two-sided comparison at 2 | Proved from RH |
| Pole separation, Abel cancellation, implication from prime decay | Proved from RH |
| $S(2)\le0$ for the actual residual | **Open** |
| Prime power decay of the limiting samples for some $\delta>0$ | **Open** |
| Vanishing at every fixed prime and simplicity | **Open**, equivalent under RH to either of the previous two estimates |

The additional estimates are named propositions or explicit hypotheses.
None is declared as an axiom. The conditional conclusions use the
derivative of the actual Riemann zeta function.
