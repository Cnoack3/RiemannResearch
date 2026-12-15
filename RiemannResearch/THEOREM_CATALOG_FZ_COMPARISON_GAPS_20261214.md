# Shifted comparison and the sine-Palm law

All declarations are in `RiemannResearch.Analysis.FZInterval`.
See [the derivation and exact hypotheses](RH/FZShiftedComparison.md).

## Main results in order of relevance

1. **Checked incompatibility.** Positive-tilt `ShiftedComparison` forces
   `SeparatedBulk` and an interval of vanishing dyadic consecutive gap CDF.
   It contradicts `GUESpacings P`. The latter remains **Open**.
   The variant using `ConditionIV P` also requires `SinePalmForwardLaw P`.
   Neither a two-point law nor an unconditional spacing law is inferred.
2. **Unconditional.** Joint shifted energy over a logarithmic phase mesh,
   the two-circle divisor identity including center zeros, exact removal
   of the actual moving multiplier, and the weighted grid cover.
3. **Conditional research reduction.** `AnnularComparison` gives
   `LocalMass`, and for positive tilt logarithmic star discrepancy and
   the periodic absolutely continuous limit under the profile hypotheses.
   **Open** — the summed clipped excess bound, uniformly in phase.
   The old `ShiftedComparison` and the unconditional endpoint remain **Open**.

## Module index

### [FZRecenteredJensen](Analysis/FZRecenteredJensen.lean)

`product_zero_mark`, `recentered_count_lt_two`, `recentered_lower`, `recentered_disk`, `maximum_on_disk`

### [FZLocalSeparation](Analysis/FZLocalSeparation.lean)

`circleCap`, `local_small_disk`, `small_tube_mem`, `small_tube_unique`

### [FZInterlacedSamples](Analysis/FZInterlacedSamples.lean)

`phaseMesh`, `meshKey`, `meshKey_inj`, `cauchy_dilate`, `mesh_weight_sum`, `mesh_energy_identity`, `mesh_energy_bound`

### [FZMeshEnergy](Analysis/FZMeshEnergy.lean)

`scaled_grid_energy`, `blockReserve`, `block_reserve_step`, `weighted_block_sum`, `block_log_le`, `meshStack_sum`

### [FZCrowdedTubes](Analysis/FZCrowdedTubes.lean)

`nearCore`, `crowdedRow`, `crowded_le_mass`, `small_crowded_zero`, `crowd_cost`, `crowded_product_bound`

### [FZCrowdedMesh](Analysis/FZCrowdedMesh.lean)

`crowdedCount`, `coarseIndices`, `mesh_phase_mem`, `mesh_floor`, `mesh_witness`, `crowd_cover`

### [FZCrowdedBudget](Analysis/FZCrowdedBudget.lean)

`block_depth_unique`, `unweighted_tube_uniform`, `crowd_phase_bound`

### [FZComparisonPacking](Analysis/FZComparisonPacking.lean)

`comparison_width`, `crowd_bound_of_comparison`, `mesh_exception_factor`, `crowd_sparse_of_comparison`

### [FZComparisonSpacing](Analysis/FZComparisonSpacing.lean)

`omittedCopies`, `omitted_bound`, `retained_neighbor`, `retained_core`, `retained_simple_line`, `SeparatedBulk`, `separatedBulk_of_shiftedComparison`, `not_shiftedComparison_of_not_separated`

### [FZSeparatedLabels](Analysis/FZSeparatedLabels.lean)

`label_exists`, `separated_labels`

### [FZComparisonGapLaw](Analysis/FZComparisonGapLaw.lean)

`dyadic_short_bound`, `small_gap_cdf_zero`, `not_separatedBulk_of_gue`, `not_shiftedComparison_of_gue`, `not_shiftedComparison_of_conditionIV`

### [FZAnnularJensen](Analysis/FZAnnularJensen.lean)

`circleGain`, `annulusWeight`, `finite_log_mean`, `circleGain_eq`, `diskCount_le_circleGain`

### [FZAnnularCover](Analysis/FZAnnularCover.lean)

`horizontalGrid`, `annularRow`, `horizontalGrid_cover`, `grid_avoids_pole`, `tubeMass_le_annularRow`

### [FZAnnularTransfer](Analysis/FZAnnularTransfer.lean)

`annularExcess`, `annularExcess_high`, `annularExcess_bound`, `AnnularComparison`, `clipped_cost`, `localMass_of_annularComparison`, `log_of_annularComparison`, `ac_of_annularComparison`

### [FZShiftedMollifierGain](Analysis/FZShiftedMollifierGain.lean)

`shiftPolynomial`, `shiftPolynomial_analytic`, `gridProduct_at_shift`, `shiftPolynomial_finite_order`, `divisor_eq_nat`, `circleGain_mul`, `shiftPolynomial_cancellation`, `diskCount_le_shifted_difference`

### [FZAnnularShiftedRow](Analysis/FZAnnularShiftedRow.lean)

`productRow`, `annularRow_eq_productRow`, `annularExcess_eq_product`
