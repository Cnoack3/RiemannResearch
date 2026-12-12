# FMZ, primorial schedules, and the Pareto DPP comparison

This section audits the source at commit
`861448e13f0cc3b9d3e781aec8c249d822751805`. It records the exact statements
and assumptions of existing modules. No independent verification job was run
for this audit; publication verification belongs to the containing checkpoint.

## Moving FMZ tests retain their entire Fourier cost

Write

\[
h(T)=\frac{(\log\log T)^2}{\log T},\qquad
\mathcal M_2(T)=\sum_i |a_{T,i}|
\left(1+\sum_{p\in P_T}|k_{T,i}(p)|\log p\right)^2.
\]

In `Analysis/ActualPrimeTorusFMZRate.lean`,
`eventually_fourierSeries_remainder_loglog` bounds the signed difference
between the actual zero-ordinate sampling functional, its Haar term, and its
prime-density term by `K * h(T) * M₂(T)`. The constants and height threshold
precede the prime set, dimension, coefficients, and frequencies. Thus these
data may move with height. The theorem
`tendsto_moving_fourierSeries_remainder_loglog` requires precisely
`h(T) * M₂(T) → 0`, together with summability of each weighted Fourier series.

The audited revision required a quarter-slope density estimate for
`tendsto_moving_fourierSeries_remainder`. The current theorem accepts
any `0 < a` with `UniformSelbergDensity a` and the same mass condition
`M₂(T) / log T → 0`. The stronger slope changes the horizontal coefficient.
The inverse-log rate still requires a density provider. The
[FMZ catalog](THEOREM_CATALOG_FMZ_20261028.md) records the joint contour
band, the conditional 8/5 and 2 bounds and their distinct inputs.

### A smaller detector for the inverse-log estimate

Write $L=\log T$. The explicit open hypothesis
`MovingSlopeTwoExcess (75 / 14)` only tests the dyadic excess on
$A/L\le v-1/2\le\min(1/4,(75/14)\log L/L)$. Within that range the
required bound is $DT\exp(-2L(v-1/2))+EL$, with fixed constants.
[Moving density](Analysis/ActualMovingDetectorDensity.lean) proves
that this assumption gives full-strip slope $58/75$. In particular
the same input gives the unrestricted moving prime-torus limit under
the original squared-weight summability and $\mathcal M_2(T)=o(L)$.

[Moving rational FMZ](Analysis/ActualMovingDetectorFMZ.lean) also
gives a sharper bound for individual $u=\log(n/m)>0$. For fixed
$0\le\theta<1$ and $\log n+3u/2\le\theta L$, the quadratic coefficient
of $u^2/L$ is $2C/(4-(2\theta/5)^2)$, with error $O_\theta(1/L)$.
Here $C$ bounds the cumulative count on the shrinking strip. This
coefficient requires no full-strip density-two estimate. The proof
uses the verified Ingham profile outside the strip. The analytic
inner-strip excess estimate remains open.

The improved [overlap theorem](Analysis/ActualMovingDetectorOverlap.lean)
uses monotonicity between the detector and the Ingham–Littlewood bound.
The open width $75/14$ now gives global slope $100/89$ and the same
quadratic term with remainder $O_\theta(L^{-5})$. Width $13/7$ suffices
for $O_\theta(1/L)$ and global slope $13/15$. Both include the original
moving Fourier transfer with its full mass condition. See the
[FMZ catalog](THEOREM_CATALOG_FMZ_20261028.md) for the Lean statements.

The exact [finite-grid criteria](THEOREM_CATALOG_SELBERG_20261028.md)
further restrict the open bound at width $75/14$ to contributions
strictly below displacement $10\log L/L$ at power-of-two heights.
For width $13/7$ the corresponding displacement is $5\log L/L$.
These reductions are equivalent to the respective analytic inputs.

At width $3/7$, `moving_fmz_3_7` gives global slope $2/5$ and
keeps the $u^2/L$ factor on both sides of the split. For any fixed
$\theta<1$ in the joint band the correction to the quadratic coefficient
is $O_\theta(L^{-3(1-\theta)/7})$. Therefore any fixed positive allowance
on the near-line count constant suffices for every fixed inverse log
power, by `rational_FMZ_three_sevenths`. This narrower input is also
open. It does not imply the $75/14$ hypothesis by monotonicity.

For the latter, [the clipped moment route](Analysis/ConreyBaluyotMovingEnergy.lean)
removes the linear term with arbitrary log savings. The positive
mean-square estimate `MovingEnergyUpper (75 / 14)` remains a sufficient
analytic input. The [integer profile example](Analysis/MovingExcessProfileBarrier.lean)
explains why a family with constants diverging like $1/(2-a)$ cannot
by itself justify passage to slope two.

### Growing primorial characters

`Analysis/ActualPrimeTorusFMZPrimorial.lean` proves
`eventually_primeCharacterRemainder_chebyshev` and
`tendsto_moving_primeCharacterRemainder_chebyshev`. For a prime subset
`P(T) ⊆ {p : p ≤ z(T)}` and exponents with `|k_T(p)| ≤ B(T)`, they give

\[
|\mathrm{remainder}|
\le K h(T)\bigl(1+B(T)\vartheta(z(T))\bigr)^2.
\]

Consequently, the exact sufficient moving-data condition is

\[
\frac{(\log\log T)^2}{\log T}
\bigl(1+B(T)\vartheta(z(T))\bigr)^2\longrightarrow0.
\]

For bounded exponents, the elementary estimate `θ(z) ≪ z` makes
`z(T) = o(sqrt(log T) / log log T)` sufficient. The implemented choice
`z(T) = (log T)^(1/3)` has error

\[
O\!\left(\frac{(\log\log T)^2}{(\log T)^{1/3}}\right).
\]

The declarations `primorialCharacter_modeWeight_eq_theta`,
`eventually_primorial_boundedMode_FMZ`,
`primorialCharacter_sample_div_isBigO`, and
`tendsto_primorialCharacter_sample_div` retain the exact logarithmic height.
The all-ones primorial character has zero Haar and prime-density terms once
the selected primes contain both 2 and 3.

These are multiplicative prime-torus characters. The additive-periodic
baseline `b_W(n) = (W / φ(W)) 1_(gcd(n,W)=1)` is a different observable.
Its Ramanujan expansion does not identify it with one such character, and
its complete Fourier cost cannot be replaced by the cost of a single mode.
A comparison between the two representations is a separate mathematical
obligation.

## The prime-pair FMZ module separates sampling from evaluation at the identity

`Analysis/LogarithmicPrimePairFMZ.lean` already makes the distinction exact:

* `pairModeTest_at_identity` identifies the value of the moving test at the
  prime-torus identity with `trianglePairAverage`.
* `rational_main_short_shift` proves that the rational FMZ main term at
  `log((n+h)/n)` is zero for `0 < h < n`.
* `eventually_pairModeTest_main_zero` proves the resulting zero main term for
  the entire logarithmic short-shift test.
* `eventually_pairModeMass_le` bounds the full weighted mass by
  `100 * B * u^2 * (log X)^3` eventually.
* `eventually_pairModeMass_sq_of_sieve` improves this to `O((log X)^2)` under
  the explicit input `GPYPrimePairSieve`.

The unconditional theorem `tendsto_sampled_pairs_exp` then shows convergence
of the ordinate-sampled test to zero at height `T(X) = exp X`.
`tendsto_sampled_pairs_logPower_of_sieve` allows
`T(X) = exp((log X)^(2+ε))` under the sieve input.

The identity value retains the unknown arithmetic prime-pair mass; the
ordinate average has zero main term. These estimates therefore do not
evaluate the identity value or supply fixed unfolded interval-mass
convergence for the prime Fourier polynomial. Increasing the sampling height
improves the stated averaging error without changing this distinction.

## Pareto DPP estimates: empty limits and excluded band targets

### An actual empty-limit schedule

`RH/MellinExponentialHeightEmptyLimit.lean` uses legal prefix rank `n`,
height `T_n = exp(n+1)`, and unfolding

\[
t=T_n+\frac{2\pi x}{n+1}.
\]

The uniform arithmetic bound

\[
K_n(t,t)\le16\log(n+1)+256
\]

gives, on each fixed unfolded interval `(a,b]`,

\[
0\le\operatorname{Tr}Q_{n,[a,b]}
\le(b-a)\frac{16\log(n+1)+256}{n+1}\longrightarrow0.
\]

The module assembles this through finite Hermitian trace norm and
Hilbert–Schmidt bounds, determinants, and actual DPP count laws:
`exponentialPrefixCompression_trace_bounds`,
`exponentialPrefixCompression_traceNorm_tendsto`,
`exponentialPrefixCompression_hs_tendsto`,
`exponentialPrefixCompression_det_tendsto`,
`exponentialPrefixWindowCount_generating_tendsto`, and
`exponentialPrefixWindowCount_hole_tendsto`. The hole probability tends to
one, and `exponentialPrefixScaling_not_sine` excludes a sine-kernel limit
on this schedule.

The same diagonal inequality mathematically implies a vanishing local trace
for any schedule satisfying `log(n(T)+1) / log T → 0`. The exponential schedule
above is the specifically assembled theorem in the audited module.

### Both proposed Fourier-band limits fail at every rank on the current chart

`RH/MellinMontgomeryFourierBand.lean` contains
`no_rank_schedule_centered_sine` and `no_rank_schedule_positive_band`.

For the centered band `[-1/2,1/2]`, the unfolded arithmetic modes have
inverse Fourier support in nonnegative logarithmic time. A fixed
negative-band probe is annihilated by every arithmetic projection but fixed
by the target projection. `exists_window_opNorm_gap` and
`exists_window_traceNorm_gap` give a gap of at least `1/2` on one fixed
bounded window, uniformly in the rank and every height `T > 1`.

For the positive band `[0,1]`, the exact theorem
`positiveBandProbe_energy_le` gives a fixed unit probe `w` with

\[
\|P_{n,T}w\|^2\le\frac8{\log T}\qquad\text{for every rank }n.
\]

The proof keeps the clipped terminal logarithmic cell and uses Bessel's
inequality without any rank factor. The theorem
`exists_window_positive_band_traceNorm_gap` gives one fixed bounded window
with trace-norm distance at least `1/2`, for every rank at all sufficiently
large heights. Increasing the prefix rank or changing a primorial schedule
alone cannot produce either of these band-projection limits on the existing
Montgomery chart. A different construction or comparison is required.

## Local factors and remaining arithmetic obligations

For every positive integer `W`, not only squarefree `W`, put

\[
\mathfrak S_W(h)=\frac{W}{\varphi(W)^2}
\#\{a\bmod W:(a,W)=(a+h,W)=1\}.
\]

The Chinese remainder theorem gives

\[
\mathfrak S_W(h)
=\prod_{p\mid W}\frac{1-\nu_p(h)/p}{(1-1/p)^2},\qquad
\nu_p(h)=\begin{cases}1,&p\mid h,\\2,&p\nmid h.\end{cases}
\]

Indeed, for `p^a || W` the admissible residues number
`p^(a-1) * (p - ν_p(h))`; its contribution after normalization is
`p * (p - ν_p(h)) / (p - 1)^2`, independent of `a`.
Also `b_W = b_rad(W)`: both coprimality and `W/φ(W)` depend only on the prime
divisors of `W`. Thus prime powers in the modulus provide no additional
centering, and the effective period can always be taken to be `rad(W)`.
The convention for `W=1` is the empty product, so `b_1=1` and
`S_1(h)=1`; `W=0` is excluded.

The exact centered-correlation expansion, with a consistent overlap set, is

\[
\begin{aligned}
C_W(h;X)={}&\sum_n\Lambda(n)\Lambda(n+h)
-\sum_n\Lambda(n)b_W(n+h)\\
&-\sum_n b_W(n)\Lambda(n+h)
+\sum_n b_W(n)b_W(n+h).
\end{aligned}
\]

For fixed `W` and `h`, prime distribution in fixed arithmetic progressions
assigns the same leading coefficient `S_W(h)` to both mixed sums and the
baseline pair sum. Consequently, after accounting for endpoints and the
prime powers dividing `W`, the centered correlation is the raw prime-pair
correlation minus its truncated local factor.

The remaining obligations are substantive:

1. Local factors for primes outside `W` remain. Parity centering removes the
   odd-shift obstruction; even-shift arithmetic remains. For example, the
   Hardy–Littlewood prediction for parity-centered lag two is
   `S(2) - 2`, which is nonzero. This is a conditional prediction, not an
   asserted proved prime-pair limit.
2. A growing modulus requires uniform estimates for the mixed terms.
   Fixed-modulus PNT in progressions cannot be silently applied to `W(X)`.
3. For a growing primorial and each fixed admissible shift, the local factor
   approaches the full singular series. Proving all centered fixed-lag
   correlations tend to zero would then require the corresponding actual
   prime-pair asymptotics.
4. Preservation of fixed unfolded mass under a deterministic baseline
   change is a transfer or equivalence statement. It does not prove the
   missing prime arithmetic limit for either baseline.
5. Existing FMZ averages and auxiliary Pareto DPP count laws do not identify
   their observables with the prime Fourier interval mass, the value at the
   torus identity, or the actual zero process in the way needed to conclude
   PCC or RH.

### Source modules

All links pin the audited commit:

* [ActualPrimeTorusFMZRate.lean](https://github.com/Cnoack3/RiemannResearch/blob/861448e13f0cc3b9d3e781aec8c249d822751805/RiemannResearch/Analysis/ActualPrimeTorusFMZRate.lean)
* [ActualPrimeTorusFMZPrimorial.lean](https://github.com/Cnoack3/RiemannResearch/blob/861448e13f0cc3b9d3e781aec8c249d822751805/RiemannResearch/Analysis/ActualPrimeTorusFMZPrimorial.lean)
* [LogarithmicPrimePairFMZ.lean](https://github.com/Cnoack3/RiemannResearch/blob/861448e13f0cc3b9d3e781aec8c249d822751805/RiemannResearch/Analysis/LogarithmicPrimePairFMZ.lean)
* [MellinExponentialHeightEmptyLimit.lean](https://github.com/Cnoack3/RiemannResearch/blob/861448e13f0cc3b9d3e781aec8c249d822751805/RiemannResearch/RH/MellinExponentialHeightEmptyLimit.lean)
* [MellinMontgomeryFourierBand.lean](https://github.com/Cnoack3/RiemannResearch/blob/861448e13f0cc3b9d3e781aec8c249d822751805/RiemannResearch/RH/MellinMontgomeryFourierBand.lean)
