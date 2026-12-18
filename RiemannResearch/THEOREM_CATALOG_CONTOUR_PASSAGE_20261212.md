# One-frequency contour, reflected passage and Gaussian tests

**12 December 2026.** The first choice for continuation is the [tapered integral](DIRECT_CONTOUR.md). It needs only one frequency at each test height. For a calculation involving primes alone, see the [Gaussian block](HeatPrimeTest.md). Its analytic contour comparison is a paper result.

## The contour

All short and tapered rectangle names below are in `RiemannResearch.Analysis.PrimeCountingWindow`. They use the inclusive prefix and keep the other three edges. The common displacement scale is fixed by reflection of the actual zeta zeros.

* [ShortPowerRectangle](Analysis/ShortPowerRectangle.lean) proves the scaled norm and trace formula, the peak with an exponentially suppressed complement, and the two short-list criteria. They are `cofinal_powerReading_iff_RH` and `cofinal_positivePowerMass_iff_RH`. The list length is a deterministic sublinear function of height.
* [TaperedPrimeRectangle](Analysis/TaperedPrimeRectangle.lean) proves `tapered_full_integral`, `tapered_rectangle_identity`, `tapered_tail_le`, `tapered_cost` and the eventual inequalities in both cases. `cofinal_tapered_rectangle_iff_RH` reduces RH to the cofinal cubic contour bound.
* [TaperedRectangleGrowth](Analysis/TaperedRectangleGrowth.lean) identifies the supremum definitions, proves `taperedRectangleRate_bounds`, `taperedRectangleRate_tendsto`, `taperedRectangleRate_zero_iff_RH` and compares the rate to the origin maximum and to the tilted mean. Both differences tend to zero for all diverging row schedules and either order. The multiplier of log N in the tilted mean must also diverge.

### 18 December 2026 · The full frequency family

* [TaperedRectangleTail](Analysis/TaperedRectangleTail.lean) proves the unconditional signed factorization `taperedTail_factor`, the interval bound `taperedTail_increment` and `taperedTail_decay_bound`. The cutoff is four on the upward edge only.
* [TaperedRectangleCount](Analysis/TaperedRectangleCount.lean) assumes RH for `taperedMass_eq_area_of_RH`, `taperedRectangle_exact_of_RH`, `taperedRectangle_error_of_RH`, `taperedRectangle_two_of_RH`, `taperedRectangle_uniform_of_RH`, `eventually_taperedRectangle_uniform_of_RH`, `taperedRectangle_slope_of_RH` and `taperedRectangle_round_of_RH`. For every fixed nonnegative frequency the raw right slopes round to the inclusive count locally at every height at least one. The unconditional area facts are `taperArea_bounds` and `taperArea_increment`. The increment uses equal cutoffs.
* [TaperedRectangleContrast](Analysis/TaperedRectangleContrast.lean) proves `taperedMass_square`, `taperArea_le_taperedMass`, `taperedThree_exact`, `taperedThree_nonneg`, `taperedThree_witness` and `cofinal_taperedThree_iff_RH` without RH. The latter uses a fixed positive step with readings at 0, u and 2u. The exact vanishing `taperedThree_zero_of_RH` assumes RH.

**Conditional research reduction.** RH is the explicit working hypothesis for the count recovery at an arbitrary frequency. **Open** independently of that hypothesis is the cofinal sublinear upper estimate on the three raw readings in combination. See the [identities and rounding margin](DIRECT_CONTOUR.md).

## Gaussian trace

[GaussianPrimePowerTest](Analysis/GaussianPrimePowerTest.lean) defines a finite Gaussian sum on primes, the finite complex heat atoms and the difference between the prime reading and twice the real trace. `heatAtom_norm`, `short_count`, `trace_small_of_RH`, `large_real_power` and `trace_large_of_right_zero` give the unconditional criterion `cofinal_heat_trace_iff_RH`. The general transfer `cofinal_upper_iff_RH` specializes to `cofinal_prime_reading_iff_RH` under `UniformComparison`, the eventual residual bound $3/4$ simultaneously at all indices. The uniform residual estimate and the bound on the prime readings are distinct. Only the former has a [paper proof](HeatPrimeTest.md).

[HeatPrimeInversion](Analysis/HeatPrimeInversion.lean) proves `heatWeight_square`, `heatMangoldt_square`, `heatTransform_at_atom`, `heat_vertical_integral`, `heat_finite_inversion`, `heat_logDeriv_inversion`, `summable_heatMangoldt`, `heatMangoldt_split` and `primeReading_heat_split`. The initial vertical line is any real part strictly greater than one. The exact complement contains both proper prime powers and primes above the cutoff. The move to the left edge and the uniform estimates still require formalization.

## Reflected passage and exponential tilting

The three modules live in `RiemannResearch/Analysis/`. Unless stated otherwise the namespace is `RiemannResearch.Analysis.PrimePhasePassage.SharedArray`. Let N count positive-height occurrences through T with multiplicity. Write $d_c$ for `passageDisplacement` on the cubic array with n rows and $D$ for `maximalDisplacement`. The existing reflected passage bounds give $0\le d_c\le |\Re\rho_c-1/2|$ and convergence to that upper bound at each fixed occurrence as $n\to\infty$.

### ReflectedPassageTilt

`markedOriginScore`, `edgePartition` and `tiltedOriginCDF` use the reflected origin $Y_c$, partition $Z(\tau)=\sum_c e^{\tau d_c}$ and normalized weights $e^{\tau d_c}/Z(\tau)$. For positive n and any $s\le H_n$, the critical cap, `tiltedOriginCDF_eq` and `tiltedOriginCDF_le_of_copy` give

$$
F_\tau(s)=\frac{\#\{c:Y_c\le s\}}{Z(\tau)}\le N e^{-\tau d_c}
$$

for every copy c. All copies at or below the cap have weight one before normalization. The counting lemmas are `edge_copy_sum_one` and `edgePartition_ge_weight`.

Take any $n(T),u(T)\to\infty$ and $\tau=u(T)\log N$. If RH fails, `tiltedOriginCDF_eventually_small` bounds the entire lower tail through the cap by $1/N$ eventually. By `passageEdgeThreshold_atTop` the cap satisfies $H_n\to\infty$ and `tiltedOriginCDF_escape` gives zero limiting CDF at every fixed level. The unconditional equivalence `cofinal_tilted_cap_iff_RH` tests $F_\tau(H_n)>1/2$ at arbitrarily high cutoffs. Under RH, `tiltedOriginCDF_at_cap_of_RH` gives mass one and `tiltedOriginCDF_eq_occurrenceCDF_of_RH` recovers the ordinary law on the decreasing-row schedule.

**Conditional research reduction.** On the decreasing-row schedule `rows T`, `tiltedOriginCDF_airy_iff_RH` assumes positivity of `airyFredholm s` and convergence of the ordinary `occurrenceCDF T s` to that value. Under these two inputs the same tilted limit is equivalent to RH. **Open** are the inputs at the chosen level and the arithmetic tilted limit. The ordinary limit alone allows two exceptional copies.

### ReflectedPassagePressure

`edgeTiltMean_nonneg`, `count_le_edgePartition` and `edgeTiltMean_le_maximal` supply the finite bounds. For nonempty cutoffs and $\tau\ge0$, `edgeTiltMean_entropy` proves the exact identity

$$
\tau M(\tau)=\log Z(\tau)-\log N+
\frac{\operatorname{edgeEntropySlack}}{Z(\tau)},\qquad
M(\tau)=\frac{\sum_c d_c e^{\tau d_c}}{Z(\tau)}.
$$

`edgeEntropySlack_nonneg` and `edgeTiltMean_anchor` give $\tau M\ge\tau d_c-\log N$ for every copy. Thus `edgeTiltMean_maximal` gives $M(u(T)\log N)\to D$ for the same diverging schedules, even if the supremum is unattained.

For eventually positive row counts, `edgeTiltMean_le_eighth`, `edgeTiltMean_ingham` and `edgeTiltMoment_ingham` give vanishing of every tilted moment of real order $p\ge1$ throughout $0\le v(T)\le(4/3)\log T+r\sqrt{\log T}$ for fixed real r. The proof uses the repository's eighth-moment estimate. `edgeTiltMean_gap_iff_RH` proves the equivalence with $M(u(T)\log N)-M(v(T))\to0$. **Open** is this comparison. Neither mean limit needs a Brownian or Airy input.

### ReflectedPassageProfile

In `RiemannResearch.Analysis.ActualZeroOrdinate`, `exists_ingham_exterior_slope`, `badExp_exterior_bound` and `tendsto_badExp_exterior` retain the decay rate $2/(3/2-a)$ on the exterior $t\ge a>0$ and the negative endpoint in the layer-cake estimate. Back in the passage namespace, `edgeTiltMean_le_exterior` and `eventually_edgeTiltMean_ingham_profile` bound the uniform limsup of M over positive n and $0\le v\le B\log T$ by $\max(0,3/2-2/B)$ for $B>0$. This gives $1/6$ at $B=3/2$ and $1/4$ at $B=8/5$. `edgeTiltMean_ingham_limsup` gives convergence to zero for eventually nonnegative v with $\limsup v/\log T\le4/3$, with no rate of approach required.

[Chourasiya and Simonič, Theorem 1](https://arxiv.org/abs/2507.15184) supplies the literature comparison for the density exponents. The proofs use the repository's actual-zero bounds. [Tracy and Widom](https://arxiv.org/abs/hep-th/9211141) identify the reference edge law only.
