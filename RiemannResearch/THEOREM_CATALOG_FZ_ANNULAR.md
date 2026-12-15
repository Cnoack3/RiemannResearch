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
* **Open in Lean.** The [phase-local proof](RH/FZPhaseSelberg.md)
  derives these estimates by Poisson summation, two taper lengths,
  interpolation and moving Jensen centers. The unconditional $O(T)$
  estimate at every prescribed frequency still requires the following inputs.
  * Open — uniform discrete mollified square (3) in the note.
  * Open — vector interpolation and exponential decay (14).
  * Open — the actual Jensen center and circle estimates (15)–(18).
  * Open — the dyadic assembly establishing (1).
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
