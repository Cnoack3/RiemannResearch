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

## Prescribed frequency

**Open in Lean** — remove the null exceptional set. For one prescribed frequency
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

`flatError`, `flatError_average`, `flat_average_bound`, `flatMollifier_le`, `flatError_right`, `unscale`, `unscale_re`, `unscale_im`, `unscale_scaled`, `flatSample`, `flatSample_represents`, `flatSample_axis`, `unscale_height`, `flatSample_analytic`, `flatSample_growth`, `flatSample_right`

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
