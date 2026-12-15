# FZ vertical moments and prime boxes, 2026-12-15

The namespace is `RiemannResearch.Analysis.FZInterval`. See the [proof and source map](RH/FZVerticalAssembly.md) and [previous common shift argument](RH/FZCommonShift.md). All zero sums use the actual multiplicity space `Copies T`.

## Established estimates and identities

* `ordinary_taper_exact`, `two_taper_identity`, `flat_tail_exact`, `flat_right_square`, `wide_zeta_growth` and `period_comparison` identify the polynomials, bound the right face by 36/X per square, control strip growth and account for the integer part of every shift.
* `gram_energy`, `phase_gram_exact` and `horizontal_steps` retain the exact Gram and real-part contributions. `total_tilt_eighth`, `step_square`, `gram_uniform` and `horizontal_joint_bound` give the squared horizontal cost O((K+1)³/log² T) for (K+1)³ ≤ log² T and 2πα(K+1) ≤ (log T)/32. The first-moment sum tends to zero for K=o((log T)^(2/3)).
* `weighted_band_zero` holds for arbitrary moving finite subsets of 0 < |2παk| ≤ (log T)/4. `joint_band_zero` includes the unweighted term at K=o((log T)^(2/3)) for any proved profile. `prime_boxes_two_thirds` specializes to a prescribed positive prime resonance with coprime numerator and denominator. Its conclusion is simultaneous in location and positive width for the finite projection.
* `lattice_mean_zero` and `prime_power_mean` give vanishing mean absolute ordinate sums divided by T for K→∞ and K³=o(log² T), using both signs of the exponent. There is no individual large-power conclusion.
* `interval_iff_irrational_boxes` and `prime_interval_iff_tails` are equivalences. The constants in the two box tests are independent. The second equivalence uses `resolved_slide_zero` to remove the bands proved above.

## Conditional research reductions

* `verticalMoment_of_flat` constructs the analytic family with P=8 from `FlatSamples`. `verticalMoment_of_periods` reduces this to two concrete `PeriodInputs` with exponents 6/κ < p < q < 1/2 for κ>12. `verticalMoment_two_tapers` fixes exponents 1/3 and 2/5.
* `fujii_two_tapers` uses the same two hypotheses to get O(1/log T) for the uniform probability discrepancy for both signs of α. `annular_of_flat` supplies the annular comparison at cκ<1 under its displayed width and height constraints.

## Open obligations

| Status | Input | Needed for |
| --- | --- | --- |
| Open in Lean | Continuous mollified mean bound and fixed-shift decay for the ordinary tapers at integer-adjusted heights. The paper argument uses BCHB and Li–Radziwiłł. | Both scalar period inputs |
| Open in Lean | Uniform low-degree approximation to the actual deviation, including the error of the smooth approximate functional equation and the tail of the reduced fractions. | Both scalar period inputs |
| Open in Lean | The large-measure restriction estimate for the approximating polynomials and the support and plateau estimates for the chosen weights. | Both scalar period inputs |
| Open | `TailFlat` at both prescribed widths at each resonance. This includes the remaining horizontal frequencies and the high-frequency signed contribution. | Full FSZ Conjecture 1 at that resonance |

The scalar period inputs have a paper derivation. No proof of the full two tail estimates is claimed. The Fourier estimates above use no period input, RH, simplicity or pair correlation.

## Declaration index

### [FZFlatBoundary](Analysis/FZFlatBoundary.lean)

`flatError`, `flat_error_sum`, `flat_tail_exact`, `flat_right_square`, `sharp_left_growth`, `flat_left_growth`, `chi_left_growth`, `wide_zeta_growth`

### [FZVerticalBlock](Analysis/FZVerticalBlock.lean)

`verticalChart`, `verticalRow`, `row_represents`, `chart_re`, `chart_im`, `row_axis`, `rowConstant`, `GoodRow`, `row_good`, `heightShell`, `shellRadius`, `shellMoment`, `FlatSamples`, `VerticalBlock`, `below_card`, `block_shell`

### [FZVerticalAssembly](Analysis/FZVerticalAssembly.lean)

`VerticalBlock.join`, `block_initial`, `shell_one`, `shell_next`, `block_all`, `verticalMoment_of_flat`, `fujii_of_flat`, `annular_of_flat`

### [FZTaperSamples](Analysis/FZTaperSamples.lean)

`logStep`, `taper_clear`, `two_taper_identity`, `two_taper_square`, `TaperSamples`, `flat_of_taper`, `verticalMoment_of_tapers`, `ordinaryEnergy`, `error_le_energy`, `ShiftCertificate`, `uniform_of_certificate`, `taper_of_certificates`

### [FZShiftPeriodization](Analysis/FZShiftPeriodization.lean)

`ordinary_taper_exact`, `ordinaryPoint`, `periodSum`, `continuousMean`, `deviation`, `Plateau`, `period_comparison`, `PeriodInputs`, `certificate_of_period`

### [FZTaperPowers](Analysis/FZTaperPowers.lean)

`taperScale`, `taperPower`, `taper_scale_large`, `taper_power_lower`, `taper_lengths`, `flat_of_periods`, `verticalMoment_of_periods`

### [FZTwoTaperFujii](Analysis/FZTwoTaperFujii.lean)

`stripHeight`, `verticalMoment_two_tapers`, `fujii_two_tapers`

### [FZPrimeBoxSpectrum](Analysis/FZPrimeBoxSpectrum.lean)

`horizontalMode`, `weightedMode`, `mode_exact`, `rate_lower`, `omega_abs`, `horizontal_band`, `horizontal_vanish`, `weightedError`, `weighted_exact`, `weighted_limit`, `weighted_majorant`, `weighted_band_zero`

### [FZBoxProjection](Analysis/FZBoxProjection.lean)

`frequencyBlock`, `block_index`, `block_size`, `projection`, `project_le`, `slide_project_le`, `lowCoefficient`, `split_coefficient`, `block_horizontal`, `projected_band_zero`, `prime_low_boxes`

### [FZPhaseGram](Analysis/FZPhaseGram.lean)

`aligning`, `align_le`, `align_eq`, `gram_energy`, `gram_l1`, `phaseRow`, `phase_gram_exact`, `scaled_row_cost`, `count_log_one`, `gram_uniform`

### [FZCoshSteps](Analysis/FZCoshSteps.lean)

`total_tilt_eighth`, `cosh_increment_le`, `coshStep`, `cosh_step_sum`, `cosh_step_bound`, `stepMarks`, `step_square`

### [FZHorizontalSieve](Analysis/FZHorizontalSieve.lean)

`stepSignal`, `horizontal_steps`, `horizontal_steps_bound`, `horizontal_joint_bound`, `legal_band`, `joint_spectrum_zero`

### [FZCenteredWidths](Analysis/FZCenteredWidths.lean)

`FlatBox`, `smaller_flat`, `flat_sub`, `flat_of_small`, `ramps_of_flat`, `small_of_irrational_pair`, `interval_iff_irrational_boxes`

### [FZPrimeBoxTail](Analysis/FZPrimeBoxTail.lean)

`landauBlock`, `landau_block_zero`, `joint_band_zero`, `prime_boxes_two_thirds`, `resolvedSlide`, `tailSlide`, `slide_decomposition`, `resolved_slide_zero`, `TailFlat`, `flat_iff_tail`, `prime_interval_iff_tails`

### [FZLatticeMean](Analysis/FZLatticeMean.lean)

`horizontal_norm_identity`, `lattice_mean_bound`, `lattice_mean_zero`, `prime_power_mean`
