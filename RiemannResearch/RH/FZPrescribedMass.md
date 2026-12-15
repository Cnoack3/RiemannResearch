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

## 4. The unconditional bound and a shorter signed test

Fix $S\ge2$, an integer $1<X\le\sqrt S$, and $\alpha>0$. The following estimate
applies to **every** such taper, including both lengths of Section 2.
Write $L=\log S$, $H=\lceil 10L/k\rceil$ and
$R(v)=\Re\sum_{|n|\le H} A_n e^{2\pi i n v}$.

$$
 R(v)\ \le\ \sum_{|n|\le H}|A_n|
 \ \ll_\alpha\ S(1+L)^3(1+\log X)^2. \tag{A}
$$

The [fourth moment of the taper](../Analysis/FZTaperFourthMoment.lean) follows
by squaring it. At product $m$ the convolution has at most $d(m)$ summands of
modulus at most one, with both cutoffs imposed. The interval mean-value theorem
bounds its energy on $[-T,T]$ by $O((T+X^2)(1+\log X)^4)$.
Combining with the [actual zeta fourth moment](../Analysis/ActualZetaSquareResidualBound.lean)
gives [taper_mean_interval](../Analysis/FZContinuousMoment.lean) for $T\ge S$,
$$
 \int_{-T}^{T}|P_X(t)|^2\,dt
 \ll T(1+\log T)^2(1+\log X)^2.
$$
The [Gaussian integration](../Analysis/FZGaussianMean.lean) uses nested
windows of radius $\alpha(n+1)S$ and a majorant with summable weights
$(n+1)^3e^{-n}$. Thus $|A_n|\le A_0\ll\alpha S(1+L)^2(1+\log X)^2$.
Counting harmonics proves [twistTrace_polylog](../Analysis/FZTraceBound.lean).
The power of $1+L$ in (A) is five at fixed positive taper exponents.

### Compression with the signs intact

Let $M\ge1$, $D_M(y)=\sum_{0\le j<M}e^{2\pi i j y}$, and set
$$
 Q_M(d)=\Re\sum_{0\le i,j<M} A_{d+j-i}e^{2\pi i(d+j-i)v}
 =\int_{\mathbb R}\cos(2\pi d(v-x))|D_M(v-x)|^2 f(x)\,dx .
$$
The [block integral](../Analysis/FZTwistBlocks.lean) gives $Q_M(d)\le Q_M(0)$.
For an integer $r\ge0$ with $rM\ge H$, sum over $d=-rM,\ldots,rM$ in steps of $M$.
For each fixed $i$ the indices $d+j-i$ fill one interval containing $[-H,H]$
exactly once. The extra frequencies cost at most the absolute Fourier tail
from Section 1 per row. Hence [trace_compression](../Analysis/FZFejerCompression.lean) gives
$$
 M(R(v)-B_\alpha)\le (2r+1)Q_M(0). \tag{B}
$$
Conversely, if $M\le H$ and $R(w)\le U$ for all $w$, then $Q_M(0)\le M U$.
Indeed integrate $U-R(v+y)$ against the nonnegative kernel $|D_M(y)|^2$
on the unit circle. Its integral is $M$ and its Fourier support lies in $|n|<M$.

Take $0<\delta\le 10/k$, $M=\lceil\delta L\rceil$ and
$r=\lceil10/(k\delta)\rceil$. For $u\le1/2$ the Lean theorem
[signed_iff_short](../Analysis/FZTraceConvolution.lean) gives the equivalence
of the signed endpoint with $Q_M(0)\ll M S$ uniformly in $v$ at the same
admissible taper lengths. Thus all required multiplicative frequencies
satisfy $e^{2\pi\alpha |n|}<S^{2\pi\alpha\delta}$ by
[short_frequency](../Analysis/FZShortTwists.lean). The fixed $\delta$ can
be arbitrarily small. The comparison constant in (B) depends on it.

## 5. Removing zeta and all infinite tails

Here $N=\lceil8 S L\rceil$ denotes a Dirichlet cutoff, distinct from the harmonic
cutoff $H$. Assume $L\ge8$. Write $s=1/2+it$ and
$$
 E_N(t)=\sum_{m\le4N}m^{-s}-4\sum_{m\le N}(4m)^{-s}.
$$
Subtract the Euler approximations at $4N$ and $N$ with multiplier $4^{1-s}$.
Their polar terms cancel exactly and $1\le|1-4^{1-s}|\le3$. For
$\Delta=(1-4^{1-s})\zeta(s)-E_N(t)$,
[eulerSection_error](../Analysis/FZEulerSection.lean) and
[sectionDefect_gaussian](../Analysis/FZEulerDensity.lean) give
$$
 |\Delta|\le 48/\sqrt N\quad (|t|\le S L),\qquad
 e^{-(t/S)^2}|\Delta|^2\le (9216/N)e^{-(t/S)^2/4}
 \quad(t\in\mathbb R).
$$
The first estimate uses the corrected Euler error for small ordinates,
the oscillatory bound for $2\le |t|\le SL$ and conjugation for negative $t$.
Outside this interval the global error $48(1+|t|)/\sqrt N$ suffices.

Define $g$ by replacing $\zeta(s)$ by $E_N(t)$ in $f$, with $t=x/\alpha$.
Since $|B_X|\le X$ and $X^2\le S$, both $f\le18g+e$ and $g\le18f+e$ hold, where
$$
 e(x)=\frac{2304}{L}\exp\left(-\frac{x^2}{4(\alpha S)^2}\right).
$$
For $M\le D L$ the integrated cost of $e(x)|D_M(v-x)|^2$ is at most
$2304D\sqrt{4\pi}\,\alpha MS$. We can take $D=\delta+1$.
This is the [two-sided comparison](../Analysis/FZEulerTwists.lean).
It establishes the full error estimate for this longer Euler polynomial route.

### A finite sum with explicit resonances

Expand $D_M(v-x) E_N(x/\alpha) B_X(1/2+ix/\alpha)$ as
$\sum_i c_i e^{i\omega_i x}$. The indices are $i=(j,m,d)$ with
$0\le j<M$, $1\le d\le X$, and $m$ from two lists. Use $a_m=1$ for $1\le m\le4N$,
and $a_m=-4$ for the second list $m=4,8,\ldots,4N$. Both copies remain.
Then
$$
 c_i=e^{2\pi i jv}\frac{a_m b_X(d)}{\sqrt{md}},
 \quad b_X(d)=\mu(d)\frac{\log(X/d)}{\log X},\qquad
 \omega_i=-2\pi j-\frac{\log(md)}{\alpha}.
$$
The [spectrum identity](../Analysis/FZEulerSpectrum.lean) and the
[Gaussian Gram identity](../Analysis/FZGaussianGram.lean) give exactly
$$
 \int_{\mathbb R}|D_M(v-x)|^2g(x)\,dx
 =\sqrt\pi\,\alpha S G,\qquad
 G=\Re\sum_{i,j} c_i\overline{c_j}
      e^{-(\alpha S)^2(\omega_i-\omega_j)^2/4}.
$$

Let $G_{\rm near}$ restrict the double sum to
$|\omega_i-\omega_j|\le 6\sqrt L/(\alpha S)$. The raw coefficient sum
is at most $4\cdot 5 N X M\le180(\delta+1)S^4$. The discarded pairs
have Gaussian factor at most $S^{-9}$. Therefore
[prescribed_far_error](../Analysis/FZNearTwists.lean) gives
$$
 |G-G_{\rm near}|\le 32400(\delta+1)^2/S.
$$
In particular the far pairs cost only a bounded error in the unnormalized
integral. Exact coincidences enter with weight one. With the same constraints
on $\delta,u$, [signed_iff_near](../Analysis/FZNearTwists.lean) gives
$$
 \text{SignedTwists}(\alpha,l,u)\quad\Longleftrightarrow\quad
 \text{NearTwists}(\alpha,\delta,l,u).
$$
The right side asks for $G_{\rm near}\ll M$ for all phases at some admissible
integer $X$ for each sufficiently large $S$. Using two bands as in Section 2
gives the conditional theorem **phaseSelberg_of_near**.

The [raw diagonal](../Analysis/FZGramDiagonal.lean) has size at least
$M\log(4N+1)$ already from $d=1$ and the first list. Therefore
$G_{\rm near}\le BM$ requires the real off-diagonal sum, including exact ties
between distinct indices, to be at most $M(B-\log(4N+1))$. Taking absolute
values of the individual ungrouped summands cannot suffice.

[Prime resonances](FZPrimeResonances.md) gives the exact product coefficients,
the prime-power grouping and its phase-averaged diagonal, and a saving of
one logarithm in the translation mean. It also gives a separate paper
argument for the uniform estimate at rational multiples of $\log p/(2\pi)$.
Its continuous twisted second moment and the complete transfer remain
open in Lean.

## 6. Remaining proof obligation

The missing theorem is still (3) for the actual critical-line product, uniformly
over all translations at suitable pairs of lengths. The finite near-pair criterion gives a separate sufficient route. It
still needs a uniform signed estimate at two lengths. This route avoids the
smooth approximate functional equation at the price of longer polynomials. For the paper route the remaining work includes
the actual smooth approximate functional equation (4), control of the discarded Fourier
and truncation errors, reduction to (7)–(9), the kernel expansion with its remainder,
and their assembly with the arithmetic bounds. The proof for the logarithmic term
in (10) does not by itself bound the full kernel in (7). No published estimate is
used as a Lean axiom. See [the research note](FZPhaseSelberg.md) for the proposed
argument and its publication references.
