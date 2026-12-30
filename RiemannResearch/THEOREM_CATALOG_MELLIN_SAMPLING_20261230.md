# Mellin sampling at zeta ordinates

Source is the nine-page note *Mellin sampling at zeta ordinates*. All files are in
`RiemannResearch/Analysis`. The main declarations are under
`RiemannResearch.Analysis.UnitProbe.MellinSampling`.
The frequencies use `ThreePrimeFirstGap.ordinate` and `Zeta23.Ncount` with multiplicity.
The laws use `UnitProbe.heights` and `ordinarySine`.

## Established results

| Pages | Declaration | Scope |
| --- | --- | --- |
| 4 | `MellinSampleTranslation.boundary`, `shift_limit` | Exact dyadic boundary correction and vanishing averaged shift error for measurable tests of absolute value at most one. |
| 5 | `MellinSampleGaussian.shift_bounds`, `central_not_prime_pow`, `phase_gap`, `series_bound` | Rational enclosure, prime-power exclusion and summable prime majorant without RH. |
| 5, 8 | `MellinSampleGaussian.actual_mass_lower_log`, `MellinSamplePositive.weight_sum`, `mass_ratio`, `adjacent_masses` | For actual ordinates the weights are summable, the mass is eventually at least exp(−1/2) √R log(R)/32 and the mass divided by N(R) tends to zero. The adjacent masses sum to at most exp(R/16) times the central mass eventually. |
| 1, 6 | `empty_discrepancy`, `gap_nonzero`, `entire_extension`, `gap_ae`, `eq_of_tail` | Empty probes agree identically. Distinct probability laws disagree on some sample above any cutoff. |
| 7 | `unit_iff_cosine_tail` | Under RH, convergence of the real cosine discrepancies to zero on any positive ordinate tail is equivalent to `UnitLimit ordinarySine`. |
| 1, 7 | `criterion503_of_unit`, `criterion_of_503` | Under RH the unit limit implies the original 0.503 criterion. That implies the relaxed 0.50000019 criterion by inclusion. |
| 9 | `actual_window_decay` | (A) implies the positive-part upper bound for the actual ordinates. The height limit superior is taken after summing at fixed R. |

## Conditional research reductions

### A. Individual samples, pages 2–4

`MellinSampleDecay.interpolation_length`, `Field.mean_decay` and `actual_individual`
give the interpolation implication, optimization and transfer to the two laws.
`MellinSampleTails.sine_crowd_from_integral`, `hole_limsup` and `sine_hole` handle moment
inequalities. The inputs are in `fieldEstimates` and `Field.Estimates`.

- Open — Supply the actual crowd bound and restricted second moment and the sine determinant and void bounds.
- Open — Construct the translated fields and hole events for both clouds, including measurability and the translation identities.
- Open — Prove the good-event oscillatory estimate, including the pole contour, interpolation remainder, small-derivative set and integration by parts.

### B. Signed averages, page 5

`uniform_signed` is uniform in the center set and averaging height.
`MellinSampleGaussian.bound_of_envelope` controls the shifted factor, crossed residues,
frequency zero and reflected packet. `signed_average_decay` integrates the kernel bound.

- Open — Prove `MellinSampleGaussian.GuinandWeilEnvelope` from the explicit formula for the even Gaussian test, including the gamma-contour shift and remainder estimates.

### C. One-sided signs, pages 6–7

`one_sided_criteria` gives both equivalences under RH and `ArithmeticSignData`
for each unequal pair with the reference law. `different_laws_fail` gives the upper
fraction 0.5000001886. `MellinSampleCrossing.crossings_abs` handles the integrated
bound. `MellinSampleSmall.small_density` handles exponentially small values.

- Open — Supply the angular Jensen estimate with integrable offset, finite partition with integrated phase identity and area formula required by `MellinSampleCrossing.Inputs`.
- Open — Establish the weighted logarithmic integral in `Levels`.
- Open — Establish endpoint error bounds for positive sets and uniform sublevel sets, including the count of components and the required error term in the zero count.
- Open — Establish either passing-density hypothesis for the actual height laws.

### D. Positive part, pages 8–9

`actual_positive_dichotomy` gives the zero alternative and the eventual positive
alternative with log rate zero. `positive_criterion` gives the cofinal exponential
bound equivalence under RH, the envelope from B and the sublevel inputs in
`Levels`. It does not require the angular argument. For the page 8 illustration, `MellinSampleSeparation.laws_ne` separates pushforwards given the deterministic upper bound and the count support. Its `conditional_void_bound` handles the diagonal product estimate.

- Open — The envelope, logarithmic integral and sublevel endpoint estimates above.
- Open — The positive-part exponential bound itself. The weaker estimate from A does not supply it.
- Open — Construct the comparison process, verify its properties and supply the unbounded local count support of the sine process for the page 8 example.

These reductions use no GUE assumption. They do not establish the unit limit under RH and GRH alone.
