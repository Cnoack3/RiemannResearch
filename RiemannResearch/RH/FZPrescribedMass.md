# Prescribed frequencies and the remaining critical moment

This is a proof-status supplement to [the phase-local paper argument](FZPhaseSelberg.md).
All names are in `RiemannResearch.Analysis.FZInterval`.
For each prescribed $\alpha>0$ the critical moment is still open in Lean. The following
reductions and analytic estimates hold without spacing or statistical hypotheses.

## 1. A finite signed test using the actual zeta product

For $S\ge1$ and an integer $1<X\le S$ put
$$
 B_X(s)=\sum_{n\le X}\mu(n)\frac{\log X-\log n}{\log X}n^{-s},
 \qquad P_X(t)=\zeta(1/2+it)B_X(1/2+it).
$$
The equality with the repository's single taper is [singleTaper_eq](../Analysis/FZTaperCoefficients.lean).
Set
$$
 f(x)=e^{-(x/(\alpha S))^2}|P_X(x/\alpha)|^2,\qquad
 A_n=\int_{\mathbb R}e^{-2\pi i n x} f(x)\,dx,\qquad
 k=2\pi(\alpha/4).
$$
[criticalTwist_eq](../Analysis/FZCriticalTwists.lean) specifies this normalization.
The translation parameter $v$ below is dimensionless. The physical height is $(j+v)/\alpha$.

On the strip $|\Im z|\le\alpha/4$ replace the absolute square by
$P_X(z/\alpha)\overline{P_X(\bar z/\alpha)}$, using the analytic extension in the height.
The [product bound](../Analysis/FZGaussianProduct.lean) gives
$C S^4\exp(-(\Re z)^2/(2(\alpha S)^2))$ for the Gaussian-weighted extension.
The two [contour shifts](../Analysis/FZGaussianFourier.lean) give
$$
 |A_n|\le D_\alpha S^5 e^{-k|n|}.
$$
The constant is uniform in $X,S,n$. Let $N=\lceil10\log S/k\rceil$.
For $|n|>N$ the right side is at most $D_\alpha e^{-k|n|/2}$. Thus
$$
 \sum_{j\in\mathbb Z} f(j+v)
 =\sum_{n\in\mathbb Z} A_n e^{2\pi i n v},\qquad
 \left|\sum_j f(j+v)-\sum_{|n|\le N} A_n e^{2\pi i n v}\right|
 \le D_\alpha\sum_n e^{-k|n|/2}.
$$
[twist_periodization and twist_trace_error](../Analysis/FZSignedTwists.lean)
prove the identity with absolute convergence and the uniform remainder.
The right side is independent of $S,X,v$. Consequently an upper bound of
order $S$ for the **real part** of the retained sum is equivalent up to a bounded
additive change to that order of bound for the Gaussian square, for the same $X$.
On $S/2\le(j+v)/\alpha\le3S$ the Gaussian is at least $e^{-9}$.

The one-sided hypothesis `SignedTwists α l u` asks for such an upper bound at some integer
$X=X(S)$ with $1<X$ and $l\log S\le\log X\le u\log S$, simultaneously at all translations.
The stronger sum of absolute values also suffices. The finite sum includes $n=0$
and exact resonances. No estimate of order $S$ for this polynomial is assumed
in the Fourier decay theorem.

## 2. From the moment to zero counts

For a target $0\le b<1$ one can take $b/2<l\le u<v\le w<1/2$.
[phaseSelberg_of_signed](../Analysis/FZSignedTwists.lean) uses the two bands
$[l,u]$ and $[v,w]$. Its weaker input version [prescribed_phase](../Analysis/FZProgressionMoment.lean)
uses two translated progression moments directly. The estimates are uniform in phase
and in the nonnegative tail threshold for every fixed width.

* Exact subtraction of the two logarithmic tapers makes the coefficients flat through
  the shorter length. The right-face bound follows from the Möbius tail, uniformly in
  height. [FZFlatFaces](../Analysis/FZFlatFaces.lean) also proves the side growth bound.
* [FZDyadicSampling](../Analysis/FZDyadicSampling.lean) partitions the actual nodes at half
  the largest remaining height. For $b/2<p<l$ it can discard the nodes below $2T^{p/l}$.
  At most $(2\alpha+2)T^{p/l}$ nodes are discarded. Each omitted core tube costs
  $O_\epsilon(T^\epsilon)$ by the local zero count, so $\epsilon=1-p/l$ suffices.
* [The two rectangles](../Analysis/FZRemoteInterpolation.lean) retain any square decay
  rate $a<2p$ with $0<a\le1$. The right face need not be near the critical line.
  [The squared levels](../Analysis/FZSquaredLevels.lean) pay a summable geometric cost
  at each rate $d$ with $b<d<a$.
* Write $Q=\zeta M$. The corrected product $Q(2-Q)$ has error $-(Q-1)^2$ exactly.
  [FZSquareTube](../Analysis/FZSquareTube.lean) checks analyticity on each required disk,
  the pole exclusion, the center and boundary tests, and absorption of the fixed width
  by adding $e^{1/(2\alpha)}$ to the level. The radius parameter is $\kappa=1/d$.
  This proof uses the core and exterior split already in the repository.
* [FZPrescribedMass](../Analysis/FZPrescribedMass.lean) yields local mass at every
  $0\le c<2p$, the aggregate annular bound and logarithmic star discrepancy.
  [FZPhaseSelberg](../Analysis/FZPhaseSelberg.lean) keeps the line atom in the layer cake.

## 3. Arithmetic facts available for the paper route

[Translated Poisson summation](../Analysis/FZProgressionPoisson.lean) proves (5)
after scaling by the step, for smooth compactly supported functions.
[Ratio packing](../Analysis/FZRatioPacking.lean) bounds the number of distinct ratios
$r/s$ with $rs\le4D^2$ and $|\log(r/s)-v|\le\delta$ by $1+2\delta(4D^2+1)$.
[resonance_sum](../Analysis/FZResonanceSum.lean) controls the sum over shells
$D=2^j$ and harmonics of any fixed positive step $h$. With width $S^{-a}$,
$D\le S^u$, coefficient envelope $M D^{b-1}$, $\tau>0$, $b+\tau\le1$
and $0\le(1+b+\tau)u\le a$ for nonnegative $u$ and $1+b+\tau$, the bound is
$11M(1+6/h)(1-2^{-\tau})^{-2}$.

For a finite set of excluded primes $B$ put $P(B)=\prod_{p\in B}(1-1/p)^{-1}$.
[The two tapers](../Analysis/FZCoprimeTapers.lean) satisfy (11) with a common
constant times $P(B)$ and $P(B)\log X$ respectively, for every real $X\ge1$.
[The multiple sums](../Analysis/FZTaperMultiples.lean) in (12) have cost
$P(B\cup\{p:p\mid d\})/d$, times $\log X$ for the logarithmic row.
The factorization keeps the exact floor cutoff.

The [positive divisor coefficients](../Analysis/FZGcdLog.lean)
$a(d)=\sum_{e\mid d}e\Lambda(e)\varphi(d/e)$ satisfy
$$
 \sum_{d\mid m} a(d)=m\log m,\qquad 0\le a(d)\le d\log d .
$$
Together with [the harmonic bound](../Analysis/FZExclusionMean.lean), they yield
[rationalForm_bound](../Analysis/FZRationalForm.lean) for (10), including both signs,
$$
 |F_B(U,V,c)|\le K P(B)^2(1+\log X)\bigl(|c|+2(1+\log X)\bigr).
$$
Here $1\le U,V\le X$. For $B$ the prime divisors of $q\ge1$, $|c|\le H\log X$,
$\log X\ge1$, [rational_subpower](../Analysis/FZRationalSubpower.lean)
allows any subset of the divisor square of $q$, with independent auxiliary
cutoffs and coefficients of absolute value at most one. After division by
$\log^2 X$ its absolute sum is $O_{H,\epsilon}(q^\epsilon)$ for every $\epsilon>0$.

## 4. Remaining proof obligation

The missing theorem is still (3) for the actual critical-line product, uniformly
over all translations at suitable pairs of lengths. The Gaussian signed criterion
above is a separate sufficient route. For the paper route the remaining work includes
the actual smooth approximate functional equation (4), control of the discarded Fourier
and truncation errors, reduction to (7)–(9), the kernel expansion with its remainder,
and their assembly with the arithmetic bounds. The proof for the logarithmic term
in (10) does not by itself bound the full kernel in (7). No published estimate is
used as a Lean axiom. See [the research note](FZPhaseSelberg.md) for the proposed
argument and its publication references.
