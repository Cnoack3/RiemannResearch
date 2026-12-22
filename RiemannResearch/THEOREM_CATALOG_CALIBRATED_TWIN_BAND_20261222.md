# Calibrated prime minors, summatory jumps and twin windows

[CalibratedMultiplicity](Analysis/CalibratedMultiplicity.lean) and
[CalibratedTwins](Analysis/CalibratedTwins.lean) formalize reductions from
the user-provided *Prime Bands and Zeta Multiplicity*, pp. 2–4, with the
two-prime test from [PrimeParetoInversion](Analysis/PrimeParetoInversion.lean).

- Established identities and equivalences. Under RH, `psi_minor_sum` writes the
  logarithmic-derivative explicit formula at width a > 1/2 using jumps of the
  summatory function. `row_minor_sum` is the product version. On actual zero
  occurrences, `energy_limit` takes the scale to zero at fixed height. By
  `cofinal_iff`, a strict bound below N(T)+2 cofinally is equivalent to RH
  and global simplicity. Under RH, `row_iff_energy` equates this test with the
  pointwise von Mangoldt row bound.
- Established finite identities. `tested_eq` isolates a summatory jump by
  logarithmic interpolation. `signed_error` keeps both linear errors and the
  mixed product. `mixed_split` partitions the signed band sum by the calibrated
  loss. `mixed_limit` recovers the score at fixed window. `power_bound` and
  `finite_test` give a finite certificate with an explicit variation cost.
  `ordinary_primes` needs no hypothesis.
- Conditional research reductions. `band_iff` and `mixed_iff` require
  `Covers` and `BandControl`. The former retains every twin start in the
  dyadic interval and excludes small starts. The latter requires the tested
  identity and quantitative control of the omitted terms. `common_iff`
  compares two cofinal threshold tests under RH.
- The actual sieved starts satisfy `sites_covers` and `sites_card`. The
  reduction `sites_iff` needs only `JumpEstimate`, a uniform 1/(8X) bound
  after division by log n. Under RH and eventual positive heights,
  `joint_iff` combines that reduction with the pointwise simplicity test
  and a finite-degree signed certificate.
- [LocalizedTwins](Analysis/LocalizedTwins.lean) proves the localized
  alternative at height X². For a fixed smooth profile supported in
  [-1,1] with value one at the origin, `test_props` isolates the actual
  prime term, `test_ft` identifies the shifted Laplace transform and
  `gamma_bound` controls the archimedean contribution. The theorem
  `band_error` accounts for every zero occurrence. The uniform estimate
  `all_jumps` and its specialization `jump` prove `JumpEstimate` without RH.
  The theorem `joint` requires RH and nonzero calibration. It is a
  conditional research reduction to two independent inequalities.
  [Paper proof and height optimization](LOCALIZED_TWIN_BAND.md) includes
  the sharper RH estimates. Open in Lean for the original interpolation
  transform and for the optimized heights.
- Open. Obtain the strict cofinal lower bound for the signed twin score
  independently of twins, and the sharp upper bound for all multiplicities
  independently of simplicity. No implication from GRH or ERH to either
  inequality is asserted.

## Signed simplicity test by inverse Fourier

[Derivation and paper estimates](PARETO_MIXED_SIMPLICITY.md)
accompany [ParetoMixed](Analysis/ParetoMixed.lean).

- Established identities. `weight_fourier` and `mixed_sum` give the cosine
  transform and the absolutely convergent von Mangoldt expansion.
- Under RH, `signed_split` retains the analytic multiplicity excess and
  all off-diagonal pairs on the full inner zero set. `G_bound` gives a
  finite-scale contraction. `two_readings` encloses the integer excess.
  `square_upper` and `optimized_upper` give a three-reading bound with
  a square factor in the gap variable.
- Established under RH. `proportional_lower` proves the strict lower
  bound with subtraction 1.3206893842 N(T), for all sufficiently large
  heights and then all sufficiently large scales. `proportional_explicit`
  gives the finite-scale version with its separation cost.
- Conditional research reductions under RH. `cofinal_iff` and
  `square_cofinal_iff` characterize global simplicity. An independent upper
  bound below two at unbounded cutoffs remains open for both tests. The proportional estimate does not settle this.
- Paper only. The explicit archimedean bound, the finite prime-power
  truncation test, and the necessary scale in sections 4–6 of the note.
- Fixed-degree obstruction under RH. In
  [ParetoMixedFixedDegree](Analysis/ParetoMixedFixedDegree.lean),
  `bin_square_bound` and `occupancy_bound` count pairs within each unit
  interval. The theorem `fixed_degree` shows (A_k−M_k)/N tends to infinity
  for every fixed k. In particular `one_cannot_pass` and
  `two_cannot_pass` rule out k = 1 and k = 2 at arbitrarily large heights.
  This does not decide the variable-degree criterion. Section 8 of the
  note treats the different sine–Palm determinant on paper.

## One-point sine–Palm certificates

[SinePalmOne](Analysis/SinePalmOne.lean) and
[the derivation in section 9](PARETO_MIXED_SIMPLICITY.md) use the
one-by-one reduced Palm determinant after translating one occurrence
to zero. This order is separate from the index in ParetoMixed.

- Established. `palm_sum`, `row_inverse_fourier` and `inverse_fourier`
  give the individual and combined transforms. `simple_of_lt_two`
  certifies the particular anchor. `one_row_bound` keeps the entire
  equal-height contribution. `all_rows_iff` is a finite equivalence.
- Established under RH. `standard_mean` gives the limit 4/3.
  `standard_many` gives strictly passing anchors in every proportion
  below 2/3, and `adaptive_many` gives a proportion greater than
  0.6793106158 at sufficiently high bandwidth. `standard_more_than_two`,
  `standard_distinct` and `distinct_floor` are obstructions for the
  combined statistic. The last applies to every fixed scale in (0,2).
- Conditional research reduction. Under RH, `one_cofinal_iff` requires
  the strict bound at **all** anchors at arbitrarily large cutoffs.
  Open is an independent proof of that bound.

## Mixed prime–ordinate indicator

[ParetoMixedIndicator](Analysis/ParetoMixedIndicator.lean) and
[section 10 of the derivation](PARETO_MIXED_SIMPLICITY.md) treat the
growing index of the mixed sum.

- Established. `K_limit` selects the equal ordinate. `eventually_resolves`
  gives finite resolving indices at every fixed cutoff.
- Established under RH. `margin_exact`, `margin_limit` and `obstruction`
  preserve every repeated occurrence. `resolved_floor` recovers the exact
  excess from the signed prime reading. `resolved_dichotomy` and
  `strict_iff_resolved` determine the sign at any resolving degree.
  `sine_mixed_limit` and `sine_mixed_floor` compare both inverse Fourier
  tests. `must_grow` rules out every bounded set of indices eventually.
- Conditional research reduction. Under RH, for any schedule satisfying
  `Resolves`, `schedule_iff` leaves open positivity of the signed margin
  at arbitrarily large heights. Equality of the integer readings does
  not establish that positivity.

## Degree one at quadratic height

[Derivation and scope](GUINAND_TWIN_DEGREE_ONE.md). The following declarations
use namespace `GuinandTwinBand` except for the sieve count in `CalibratedTwins`.

- [GuinandTwinBand](Analysis/GuinandTwinBand.lean) establishes the raw band
  limit `band_limit`, the distinct-label normalization
  `empirical_zero`, `empirical_scaled_limit`, `empirical_twins_iff`, and
  the degree-one inverse transform `first_eq`.
- [GuinandBandMass](Analysis/GuinandBandMass.lean) proves `dilated_row`
  and `band_mass` with every occurrence retained.
  [TwinSiteDensity](Analysis/TwinSiteDensity.lean) gives `sites_density_zero`
  by quotient and residue counting. These inputs are unconditional.
- [GuinandTwinEnvelope](Analysis/GuinandTwinEnvelope.lean) supplies the
  Fourier and quadratic loss bounds, including `wave_bound` under RH.
  [GuinandTwinEstimate](Analysis/GuinandTwinEstimate.lean) retains the
  signed residual in `exact_split`. Under RH, `first_error` costs at most
  a constant times the survivor density. `first_error_zero` and
  `first_lower` give vanishing absolute error and the eventual lower
  bound by every fixed negative number. `first_window_iff`,
  `first_twins_iff` and `first_positive_iff` require no further estimate
  to establish the equivalences.
- [GuinandTwinDivisors](Analysis/GuinandTwinDivisors.lean) proves
  `midpoint` and `signed_divisors` unconditionally. Under RH,
  `first_plus_large` and `first_iff_divisors` transfer the moving mixed
  test to the signed comparison of complementary divisor ranges.
- Open. Prove strict excess of the small-divisor sum over the large-divisor
  sum on unbounded windows, or any fixed positive lower bound for
  `first` cofinally. The small-divisor asymptotic under RH and Dirichlet
  GRH in the note is a paper argument. No assertion of unbounded twins is
  proved by these equivalences.
