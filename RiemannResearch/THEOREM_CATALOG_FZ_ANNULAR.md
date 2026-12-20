# Annular equivalence and short-arc bounds

All declarations below are in `RiemannResearch.Analysis.FZInterval`.
See [proof and constants](RH/FZAnnularEquivalence.md) and the
[original annular transfer](Analysis/FZAnnularTransfer.lean).

## Established

* For $\alpha>0$, $0\le c<1$ the aggregate comparison is equivalent to
  local mass for some constant and to a linear bound for the full rows.
  For every $c\ge0$ one can equivalently use the clipped sum alone, the
  empty stack, or a bound uniform in all stack lengths. For $c\ge1$
  the comparison is automatic with the repository cap convention.
* The saving over the empty stack is an exact truncated energy. Summed
  over a logarithmic mesh of phases, the total saving is $O(T)$.
* Unconditionally for $0\le c<1$, fixed $\alpha>0$, the full annular sum
  and all excesses have a common integrable majorant of integral $O(T)$
  in phase. The uniform bound is $O(T(\log T)^c(\log\log T)^{1-c})$.
* For Lebesgue-almost every positive $\alpha$, simultaneously for all
  $0\le c<1$, `localMass_ae` and `annularComparison_ae` give the
  uniform linear bound, including all real heights sufficiently large,
  every phase and every stack depth. The full rows are also $O(T)$.
  `phaseTiltTail_ae` gives exponential decay inside the arc.
* On a full-measure set, `logarithmic_discrepancy_ae` gives
  $D^*(T)\ll1/\log T$ and `ac_reading_ae` gives the periodic absolutely
  continuous test limit with the stated profile hypotheses.
* [Prime resonances](RH/FZPrimeResonances.md). `sectionCoeff_initial`
  gives the exact von Mangoldt formula through $\min(X,4N)$.
  `sectionCoeff_initial_energy` bounds the harmonic energy through $X$
  by 30 when $1<X\le4N$. `product_spectrum` preserves every frequency
  test. `prime_collision_iff` classifies exact ties at prime resonances.
  `prime_near_split` separates the exact grouped diagonal from the
  remaining signed pairs, and `primeDiagonal_mean` gives its Haar mean.
* `phaseTrace_mean_polylog` saves a logarithm in the translation mean
  of the norm at every prescribed positive frequency. `sample_residues`
  gives the exact frequency scaling law, `trace_rational_bound` transfers
  uniform bounds, and `near_rational_iff` transfers the near criterion.
  `primeBlockCoeff_bound` bounds the normalized coefficient by two.
  `primeBlock_log` and `primeBlock_amplitude` give the exact pair factors.
  `primeForm_block_bound` controls the logarithmic rational main form
  after the two phase sums with a loss linear in the block length.
  The uniform endpoint via the continuous twisted second moment in the
  [paper proof](RH/FZPrimeResonances.md) remains **open in Lean**.

## Every fixed frequency under RH

[Fixed-frequency proof](Analysis/FZAnnularRH.lean) and
[derivation](RH/FZAnnularEquivalence.md#every-prescribed-frequency-under-rh).
All statements here have `RiemannHypothesis` as an explicit hypothesis.
No PCC, simplicity, GUE, `GoodBand` or pointwise comparison is assumed.

* `fejer_center_identity_of_RH` and `fejer_center_bound_of_RH` retain
  the diagonal $nN(T)$ and bound the absolute remainder by
  $D_\alpha nT$ uniformly in the phase for $2\pi\alpha n\le\log T/4$.
* `fixed_cells_of_RH` counts copies in every closed arc of length
  $1/\log T$. `uniform_soft_mass_of_RH` gives the soft bound with one
  constant and height threshold for all tilts and centers.
  `localMass_of_RH` specializes it to the endpoint definition.
* `annular_bounds_of_RH` gives `FullAnnularBound` and `AllStackBound`.
  `annularComparison_of_RH` holds for every $\alpha>0$, $c\ge0$.
  The subcritical range $0\le c<1$ is the nontrivial clipped test.
* `logarithmic_discrepancy_of_RH` gives $D^*(T)\ll_\alpha1/\log T$.
  `ac_reading_of_RH` keeps the profile and absolutely continuous test
  hypotheses, including the endpoint conditions.

## Prescribed frequency without RH

**Open in Lean without RH** — remove the null exceptional set. For one prescribed frequency
eventual `GoodBand` suffices by `localMass_of_goodBand`. No spacing,
PCC, GUE or RH assumption enters the frequency-average argument.

## Conditional research reduction for the phase-local endpoint

* The exact finite layer cake retains the line atom. A uniform localized
  Selberg tail of slope $b$ together with the unweighted bound yields
  the full annular bound at all $0\le c<b$. A moment at $b$ gives the
  tail at $b$. Thus the families with all exponents below one are equivalent.
* `phaseSelberg_ae` specializes `localMass_ae` simultaneously at all
  nonnegative window widths and nonnegative tail exponents below one.
* The exceptional Jensen groups have a finite geometric bound given
  the group counts, outer square sums and individual logarithmic estimates.
* [Prescribed frequencies](RH/FZPrescribedMass.md). The actual flat product
  has the remote-edge decay. The common-translate interpolation, squared
  Jensen levels with quadratic correction, sparse exceptional set and
  height assembly give `prescribed_phase` from two critical-line moments.
* Unconditionally, `twist_periodization` and `twist_trace_error` give the
  Gaussian square to within a bounded error using a signed polynomial of
  logarithmic degree. This holds at each prescribed frequency. The separate
  arithmetic estimates include the exact translated Poisson formula,
  near-resonance summation, both coprime Möbius tapers, their multiple sums
  and the subpower bound for the logarithmic rational main term.
* For every prescribed $\alpha>0$ and every $1<X\le\sqrt S$,
  `twistTrace_polylog` gives the uniform upper bound
  $O_\alpha(S(1+\log S)^3(1+\log X)^2)$.
* `signed_iff_short` compresses the degree to any sufficiently small fixed
  positive multiple of $\log S$ using positivity. `signed_iff_near`
  replaces the actual zeta product by a signed finite Gaussian sum using
  pole cancellation at the two Euler cutoffs. The full comparison error
  and discarded pairs are controlled. `necessary_signed_saving` bounds the
  signed off-diagonal contribution required by the endpoint. See
  [the constants and the remaining estimate](RH/FZPrescribedMass.md).
* **Open in Lean.** Supply the actual uniform progression moment (3) or
  the one-sided finite twist bound at two lengths. The formal estimates
  on the rational main term do not yet control the full kernel. See the
  [paper argument](RH/FZPhaseSelberg.md) for the proposed analytic steps.
* At positive tilt the prescribed-frequency bound would imply logarithmic star discrepancy through
  the checked smoothing transfer.

## Module index

### [FZAnnularOuter](Analysis/FZAnnularOuter.lean)

`outerScale`, `annularFactor`, `outerRow`, `outerScale_pos`, `annularFactor_nonneg`, `outerScale_eq`, `outerRow_nonneg`, `circleGain_le_outer`, `grid_card_le`, `outer_coordinates`, `outer_grid_sum`, `annular_sum_le_outer`

### [FZAnnularWindow](Analysis/FZAnnularWindow.lean)

`lowerZeros`, `lowerCost`, `phaseWindow`, `fullAnnuli`, `lowerCost_nonneg`, `lower_isolated`, `outer_strip`, `outerRow_le_window`, `fullAnnuli_le_window`, `phase_cover`, `phaseWindow_le_soft`

### [FZAnnularEquivalence](Analysis/FZAnnularEquivalence.lean)

`FullAnnularBound`, `clippedRow`, `ClippedAnnularBound`, `AllStackBound`, `clipped_sum_identity`, `clipped_of_annularComparison`, `phaseFactor`, `phaseWindow_covered`, `fullAnnuli_explicit`, `full_of_localMass`, `clipped_of_full`, `annular_nonneg`, `excess_le_clipped`, `allStacks_of_clipped`, `annularComparison_of_allStacks`, `annularComparison_of_localMass`, `annularComparison_iff_clipped`, `annularComparison_iff_allStacks`, `annularComparison_iff_localMass`, `annularComparison_iff_full`, `annular_stack_saving`, `annularComparison_iff_empty`, `annular_mesh_saving`, `annularComparison_of_one_le`

### [FZDampedModes](Analysis/FZDampedModes.lean)

`damped`, `damped_identity`, `damped_lower`, `dampedRatio`, `dampedRatio_pow`, `dampedRatio_norm`, `dampedRatio_near`, `dampedReading`, `damped_sum_bound`, `damped_abs`, `damped_detect`

### [FZPhaseWindow](Analysis/FZPhaseWindow.lean)

`annular_count_upper`, `damped_parameters`, `phaseWindow_unweighted`, `phaseWindow_split`, `windowLoss`, `windowLoss_balance`, `phaseWindow_weighted`

### [FZAnnularUniform](Analysis/FZAnnularUniform.lean)

`windowLoss_shift`, `fullAnnuli_uniform`, `annularExcess_uniform`

### [FZAnnularAverage](Analysis/FZAnnularAverage.lean)

`total_tilt_linear_log`, `arcCover`, `arcCover_nonneg`, `arcCover_one`, `arcCover_integrable`, `arcCover_integral`, `phaseMajorant`, `phaseMajorant_nonneg`, `phaseWindow_le_majorant`, `phaseMajorant_integrable`, `phaseMajorant_integral`, `phaseMajorant_bound`, `annular_phase_majorant`

### [FZWeightedSignal](Analysis/FZWeightedSignal.lean)

`markFreq`, `markSignal`, `markEnergy`, `markEnergy_integrable`, `markFreq_weight_le`, `markEnergy_integral`

### [FZMetricBand](Analysis/FZMetricBand.lean)

`gridHeight`, `gridHeight_tendsto`, `bandTerm`, `bandEnergy`, `bandTerm_nonneg`, `bandTerm_integrable`, `bandEnergy_nonneg`, `bandEnergy_integrable`, `bandEnergy_summable`, `bandEnergy_ae`, `GoodBand`, `goodBand_ae`

### [FZFejerWindow](Analysis/FZFejerWindow.lean)

`cell_mode_re`, `cell_packet_bound`, `packet_sq_modes`, `markedMode`, `markedMode_le`, `packet_expand`, `goodBand_cells`

### [FZMetricAnnular](Analysis/FZMetricAnnular.lean)

`tiltedCell`, `tiltedCell_mono`, `gridCells`, `localMass_of_goodBand`, `localMass_decrease`, `localMass_ae`, `annularComparison_ae`, `logarithmic_discrepancy_ae`, `phaseTiltTail`, `phaseTiltTail_le`, `phaseTiltTail_ae`, `ac_reading_ae`

### [FZPhaseSelberg](Analysis/FZPhaseSelberg.lean)

`arcCopies`, `scaledMark`, `phaseStrictTail`, `PhaseSelberg`, `phaseWindow_eq_arc`, `phaseWindow_layerCake`, `phaseWindow_of_tail`, `weighted_of_phaseSelberg`, `phaseStrictTail_markov`, `phaseSelberg_of_localMass`, `full_of_phaseSelberg`, `annularComparison_of_phaseSelberg`, `annularFamily_iff_phaseSelberg`, `phaseSelberg_ae`

### [FZAdaptiveJensen](Analysis/FZAdaptiveJensen.lean)

`jensen_log_discount`, `adaptiveJensen_group`, `adaptiveJensen_series`, `adaptiveJensen_total`

### [FZFlatFaces](Analysis/FZFlatFaces.lean)

`flat_average_bound`, `flatMollifier_le`, `flatError_right`, `unscale`, `unscale_re`, `unscale_im`, `unscale_scaled`, `flatSample`, `flatSample_represents`, `flatSample_axis`, `unscale_height`, `flatSample_analytic`, `flatSample_growth`, `flatSample_right`

### [FZRemoteInterpolation](Analysis/FZRemoteInterpolation.lean)

`FaceParameters`, `choose_faces`, `face_top`, `remote_edges`, `common_of_remote`

### [FZFlatSampleMean](Analysis/FZFlatSampleMean.lean)

`sampleVector`, `FlatRange`, `FlatAxis`, `FlatRange.faces`, `flat_commonShift`

### [FZDiskFamily](Analysis/FZDiskFamily.lean)

`squared_disk_family`, `disk_family`

### [FZSquaredLevels](Analysis/FZSquaredLevels.lean)

`levelFactor`, `undo_square`, `SquareLevel`, `squared_levels`

### [FZSquareTube](Analysis/FZSquareTube.lean)

`SquareLevel.mono`, `product_of_square`, `square_tube`, `thin_tube`

### [FZPrescribedMass](Analysis/FZPrescribedMass.lean)

`FlatSampling`, `mass_of_flatSampling`, `phaseSelberg_of_flatSampling`, `annular_of_flatSampling`, `log_of_flatSampling`

### [FZDyadicSampling](Analysis/FZDyadicSampling.lean)

`DyadicSampling`, `combine_blocks`, `initial_nodes`, `flatSampling_of_dyadic`

### [FZProgressionMoment](Analysis/FZProgressionMoment.lean)

`taperProduct`, `taper_subtract`, `ProgressionMoment`, `progression_card`, `flat_from_tapers`, `flat_taper_square`, `dyadic_of_progressions`, `prescribed_phase`

### [FZRatioPacking](Analysis/FZRatioPacking.lean)

`separated_card`, `logRatio`, `ratioSize`, `ratio_gap_pos`, `RatioBlock`, `ratio_block_card`

### [FZResonanceSum](Analysis/FZResonanceSum.lean)

`active_modes`, `mode_series`, `resonance_sum`

### [FZProgressionPoisson](Analysis/FZProgressionPoisson.lean)

`oscillatory`, `modulated_fourier`, `progression_poisson`, `oscillatory_summable`, `progression_poisson_bound`

### [FZGaussianFourier](Analysis/FZGaussianFourier.lean)

`GaussianBand`, `modulate`, `modulate_norm`, `GaussianBand.decay`

### [FZGaussianProduct](Analysis/FZGaussianProduct.lean)

`zeta_middle_strip`, `criticalArg`, `analyticTaper`, `weightedTaper`, `arg_re`, `arg_im`, `arg_strip`, `analyticTaper_diff`, `weightedTaper_diff`, `weightedTaper_real`, `gaussian_norm_le`, `pay_growth`, `weightedTaper_band`

### [FZGaussianTail](Analysis/FZGaussianTail.lean)

`lowModes`, `modeWeight`, `summable_modes`, `high_mode`, `cut_modes`, `GaussianBand.rpow`, `GaussianBand.lattice`, `GaussianBand.poisson`

### [FZCriticalTwists](Analysis/FZCriticalTwists.lean)

`twistRate`, `criticalTwist`, `criticalTwist_eq`, `criticalTwist_decay`, `retainedCost`, `criticalTwist_cut`, `gaussianSample`, `sampledSquare`, `sample_eq`, `samples_le_gaussian`, `samples_le_twists`, `RetainedTwists`, `progression_of_twists`, `phaseSelberg_of_twists`

### [FZMobiusTapers](Analysis/FZMobiusTapers.lean)

`muWeighted`, `muTaper`, `muTaperLog`, `muWeighted_log`, `muTaper_empty`, `muTaperLog_step`, `muTaperLog_empty_bound`, `base_tapers`

### [FZCoprimeTapers](Analysis/FZCoprimeTapers.lean)

`exclusionCost`, `muWeighted_delete`, `taper_delete`, `coprime_taper_bounds`, `coprime_tapers`

### [FZTaperMultiples](Analysis/FZTaperMultiples.lean)

`coefficient_times`, `multiples_eq`, `taperRow`, `taperRows_eq`, `taperRows_bound`

### [FZGcdLog](Analysis/FZGcdLog.lean)

`phiReal`, `weightedLambda`, `logPhi`, `sum_phiReal`, `logPhi_expansion`, `sum_logPhi`, `logPhi_bounds`

### [FZExclusionMean](Analysis/FZExclusionMean.lean)

`prime_exclusion`, `exclusion_one`, `exclusion_union`, `exclusion_harmonic`

### [FZRationalForm](Analysis/FZRationalForm.lean)

`taperTerm`, `gcd_divisor_sum`, `bilinearTaper`, `bilinearTaper_eq`, `rationalForm`, `rationalForm_eq`, `RowControl`, `row_controls`, `bilinearTaper_le`, `rationalForm_bound`

### [FZRationalSubpower](Analysis/FZRationalSubpower.lean)

`exclusion_le_divisors`, `rational_normalized`, `rational_subpower`

### [FZSignedTwists](Analysis/FZSignedTwists.lean)

`twistTerm`, `twistTrace`, `twistTerm_norm`, `twist_periodization`, `twist_trace_error`, `SignedTwists`, `sample_trace_diff`, `signed_of_retained`, `progression_of_signed`, `phaseSelberg_of_signed`

### [FZTaperCoefficients](Analysis/FZTaperCoefficients.lean)

`flatMollifier_eq`, `singleTaper_eq`

### [FZTaperFourthMoment](Analysis/FZTaperFourthMoment.lean)

`taperEntry`, `norm_taperEntry`, `taperPairs`, `taperConvolution`, `norm_taperConvolution`, `taper_square_eq`, `taperCritical`, `taperCritical_energy`, `taper_fourth_interval`

### [FZContinuousMoment](Analysis/FZContinuousMoment.lean)

`critical_taper_continuous`, `critical_product_continuous`, `zeta_fourth_symmetric`, `taper_mean_interval`

### [FZGaussianMean](Analysis/FZGaussianMean.lean)

`criticalDensity`, `density_nonneg`, `shellWeight`, `shellWeight_summable`, `shellTerm`, `shell_nonneg`, `density_le_shells`, `shell_integrable`, `shell_moment`, `integrable_shell_sum`, `gaussian_taper_mean`, `criticalTwist_le_mass`

### [FZTraceBound](Analysis/FZTraceBound.lean)

`lowModes_card_le`, `retainedCost_le_mass`, `retainedCost_polylog`, `twistTrace_polylog`

### [FZTwistBlocks](Analysis/FZTwistBlocks.lean)

`twistBlock`, `phaseVector`, `phaseWave`, `phaseWave_norm`, `twistTerm_density`, `wave_integrable`, `twistBlock_integral`, `twistBlock_le`, `twistBlock_zero`

### [FZFejerCompression](Analysis/FZFejerCompression.lean)

`split_twist_rectangle`, `trace_le_superset`, `trace_rectangle_row`, `trace_compression`

### [FZShortTwists](Analysis/FZShortTwists.lean)

`ShortTwists`, `short_block_cover`, `short_frequency`, `signed_of_short`, `phaseSelberg_of_short`

### [FZTraceConvolution](Analysis/FZTraceConvolution.lean)

`wave_haar_integrable`, `fourier_quadratic_nonneg`, `phaseTrace`, `phaseTrace_continuous`, `phaseTrace_shift`, `phaseTrace_coeff`, `twistBlock_le_of_trace`, `short_of_signed`, `signed_iff_short`

### [FZEulerSection](Analysis/FZEulerSection.lean)

`critical_point_ne`, `conjugate_nat_power`, `conjugate_approx`, `uniform_euler_error`, `quadruplePhase`, `quadruplePhase_norm`, `eulerSection`, `eulerSection_eq`, `eulerSection_error`

### [FZEulerDensity](Analysis/FZEulerDensity.lean)

`sectionDefect`, `sectionDefect_global`, `sectionDefect_gaussian`, `sectionProduct`, `sectionProduct_bounds`, `sectionDensity`, `densityAllowance`, `densityAllowance_integral`, `density_comparison`

### [FZEulerTwists](Analysis/FZEulerTwists.lean)

`sectionBlock`, `phaseVector_bound`, `phaseVector_cont`, `sectionProduct_cont`, `block_allowance`, `block_comparison`, `sectionLength`, `EulerTwists`, `square_length_bound`, `short_iff_euler`, `signed_iff_euler`

### [FZGaussianGram](Analysis/FZGaussianGram.lean)

`planeWave`, `planeWave_mul`, `planeWave_conj`, `gaussian_planeWave`, `FrequencyList`, `FrequencyList.eval`, `FrequencyList.product`, `FrequencyList.eval_product`, `FrequencyList.gram`, `FrequencyList.gaussian_gram`

### [FZEulerSpectrum](Analysis/FZEulerSpectrum.lean)

`lineAmplitude`, `criticalWave_eq`, `criticalPower_eq`, `taperSpectrum`, `taperSpectrum_eq`, `phaseSpectrum`, `phaseSpectrum_eq`, `eulerSpectrum`, `eulerSpectrum_eq`, `retainedSpectrum`, `retainedSpectrum_eq`

### [FZFiniteTrace](Analysis/FZFiniteTrace.lean)

`signedGram`, `sectionBlock_eq_gram`, `FiniteTwists`, `euler_iff_finite`, `signed_iff_finite`, `phaseSelberg_of_finite`

### [FZNearGram](Analysis/FZNearGram.lean)

`FrequencyList.nearGram`, `FrequencyList.gram_tail`

### [FZNearTwists](Analysis/FZNearTwists.lean)

`lineAmplitude_le`, `spectrum_card`, `spectrum_weight`, `spectrum_total_weight`, `nearTrace`, `prescribed_far_error`, `NearTwists`, `finite_iff_near`, `signed_iff_near`, `phaseSelberg_of_near`

### [FZGramDiagonal](Analysis/FZGramDiagonal.lean)

`FrequencyList.rawDiagonal`, `FrequencyList.nearOffDiagonal`, `FrequencyList.near_split`, `lineAmplitude_sq`, `euler_diagonal_lower`, `taper_diagonal_lower`, `FrequencyList.diagonal_product`, `retained_diagonal_lower`, `necessary_signed_saving`

### [FZSectionCoefficients](Analysis/FZSectionCoefficients.lean)

`sectionEntry`, `sectionDivisors`, `sectionCoeff`, `merge_section_lists`, `section_pushforward`, `initialTaper`, `unrestricted_taper`, `fourth_divisors`, `sectionCoeff_initial`

### [FZGroupedGram](Analysis/FZGroupedGram.lean)

`FrequencyList.SameSpectrum`, `FrequencyList.SameSpectrum.kernel`, `FrequencyList.SameSpectrum.gram_eq`, `FrequencyList.SameSpectrum.near_eq`, `FrequencyList.grouped`, `FrequencyList.same_grouped`, `sectionSpectrum`, `section_spectrum`, `productSpectrum`, `product_spectrum`, `product_diagonal`

### [FZPrimeResonances](Analysis/FZPrimeResonances.lean)

`primeKey`, `primeFrequency`, `primeKey_valid`, `primeFrequency_inj`, `primeFrequency_key`, `prime_collision_iff`, `dyadic_collision_iff`, `primeSpectrum`, `prime_spectrum`, `prime_spectrum_injective`, `prime_gram`, `prime_near_split`

### [FZPrimeDiagonal](Analysis/FZPrimeDiagonal.lean)

`distinct_phase_energy`, `productIndices`, `primeFiber`, `phase_index_injective`, `primeWave`, `primeDiagonal`, `primeDiagonal_eq`, `primeDiagonal_mean`

### [FZInitialEnergy](Analysis/FZInitialEnergy.lean)

`initial_mangoldt_bound`, `initialTaper_energy`, `sectionCoeff_initial_energy`

### [FZTraceMean](Analysis/FZTraceMean.lean)

`phaseTrace_mean`, `phaseTrace_norm_mean`, `phaseTrace_mean_polylog`

### [FZTraceScaling](Analysis/FZTraceScaling.lean)

`sample_residues`, `GaussianTwists`, `signed_iff_gaussian`, `signed_nat_mul`, `signed_rational_iff`, `trace_rational_bound`, `near_rational_iff`

### [FZPrimeBlockForm](Analysis/FZPrimeBlockForm.lean)

`primeBlockIndices`, `primeBlockCoeff`, `primeBlockIndices_le_two`, `primeBlockCoeff_bound`, `primeShift`, `primeBlock_gcd`, `primeBlock_log`, `primeBlock_amplitude`, `primeShift_sum`, `primeForm_block_bound`
