# Shifted comparison, positive-gap PCC and the sine-Palm law

Unless otherwise specified, declarations are in `RiemannResearch.Analysis.FZInterval`.
See [the derivation and exact hypotheses](RH/FZShiftedComparison.md).

## Main results in order of relevance

1. **Retired pointwise target.** Positive-tilt `ShiftedComparison` forces
   `SeparatedBulk` and an interval of vanishing dyadic consecutive gap CDF.
   It contradicts `GUESpacings P`. The latter remains **Open**.
   The variant using `ConditionIV P` also requires `SinePalmForwardLaw P`.
   Even `PositiveGapPCC` alone contradicts the comparison. Full
   `DyadicGUE2` implies the same exclusion. Under PCC, separation at
   any prescribed positive scale costs a positive fraction of labels.
   **Open** — positive-gap PCC and full dyadic GUE2.
2. **Unconditional.** Joint shifted energy over a logarithmic phase mesh,
   the two-circle divisor identity including center zeros, exact removal
   of the actual moving multiplier, and the weighted grid cover.
3. **Unconditional for almost every frequency.** The
   [annular results](THEOREM_CATALOG_FZ_ANNULAR.md) give a uniform
   $O(T)$ bound for the summed excess, all stack lengths, the full
   rows and local mass, simultaneously for $0\le c<1$ outside one
   null set of frequencies. At positive tilt this gives logarithmic
   star discrepancy and the periodic absolutely continuous limit
   under the profile hypotheses.
4. **Under RH at every positive frequency.** [The fixed-frequency proof](Analysis/FZAnnularRH.lean)
   gives the full and all-depth bounds without a logarithmic loss.
   Removing the exceptional set without RH remains open in Lean.
   Retirement of the pointwise target is a research decision. Its
   unconditional negation is not a consequence of this argument.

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

### [MicroscopicPairDeletion](Analysis/MicroscopicPairDeletion.lean)

In `MicroscopicSelbergPrimeTrace`, `pairWeight_ge_half` and
`rankTail_le_dilation` give a lower bound for the discarded dilation.
`deletedPairMass`, `deletedPairMass_le_dilation`, `deletedPairMass_rank_bound`
and `sparse_deletedPairMass` bound the two orientations of every affected
pair, including tied distinct labels. The near-rank cost is at most $4Jd$.

### [DyadicBoxDeletion](Analysis/DyadicBoxDeletion.lean)

In `DyadicAnchoredSinePairs`, `full_eq_diagonal_add_deleted`,
`diagonal_le_full`, `twice_positiveGapMass_le_box`, `dyadic_box_excess_eq`,
`boxMean_zero_of_prefix` and `upper_boundary_tendsto_zero` keep both
prefix diagonals, the original dyadic denominator and the crossing terms.

### [FZComparisonPCC](Analysis/FZComparisonPCC.lean)

`separated_prefix_eq_deleted`, `small_prefix_box_zero`,
`small_positiveGapMass_zero` and `small_dyadic_pairs_zero` force a
short interval of vanishing masses from separation.
`not_separatedBulk_of_positive_forward` only needs positive limiting
forward mass at arbitrarily small fixed widths.
`not_separatedBulk_of_positiveGapPCC`,
`not_shiftedComparison_of_positiveGapPCC` and
`not_shiftedComparison_of_dyadicGUE2` give the exclusions.
`positive_deletion_density_of_positiveGapPCC` gives a strictly positive
lower bound for the deletion fraction under PCC for each fixed separation.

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
