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

## Conditional research reduction

**Open** — a uniform $O(T)$ bound, equivalently any of the linear tests.
At positive tilt it would imply logarithmic star discrepancy via the
checked smoothing transfer. No spacing or RH assumption enters the estimates.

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
