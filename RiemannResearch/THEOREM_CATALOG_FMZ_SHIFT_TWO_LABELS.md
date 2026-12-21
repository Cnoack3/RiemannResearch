# Shift-two FMZ sums on labeled zeros

Source: the supplied FMZ research agenda §1 and *FMZ Multi-Prime Limits* §§25–26.

[Lean source](Analysis/FMZShiftTwoLabels.lean) in namespace
`RiemannResearch.Analysis.FMZShiftTwo`.

## Finite results

* `actual` specializes the exact sinc-squared row to the positive zeta-zero copies up to (2X+3)².
* `distinct_phases` separates cosine difference and sum phases. `off_diag` removes only the matching index.
* `flux_step`, `cancel_step` and `cancel_bound` give discrete summation by parts with both endpoints and the full coefficient at every exact alias.
* `branch_bound` and `trim_bound` bound a selected discarded family by iterated discrete variations. The selector may use the two ordinates without identifying labels.
* `parity_row` and `split_phase` retain both diagonals, both phase branches and all discrepancies for an arbitrary replacement row. None requires simplicity.

## Conditional research reduction

`near_margin_iff` transfers a cofinal strict margin between the actual sum and a short sum given a limit of their difference. It does not assert that limit or a positive margin.

* **Open in Lean**. Supply the parity comparison, mode estimates, and diagonal asymptotics in [the paper argument](Analysis/FMZShiftTwoLabels.md).
* **Open in Lean**. The [opposite logarithmic terms](Analysis/FMZShiftTwoPhases.md) and their numerical sign certificate are paper and integer-arithmetic calculations.
* **Open analytically**. Obtain a fixed positive excess over Si(2π)/(2π) − 2 for the short difference sum without using a lower bound for prime pairs.

## Signed filters with shrinking support

* `average_phase` keeps both sine and cosine coefficients for finite signed averages.
* `filter_support` erases the part outside a prescribed common support of both coefficients.
* `calibrate` proves the exact simultaneous normalization for two linear functionals and records the signed residual.
* `shrinking_margin_iff` transfers the strict target given the comparison with the continuously averaged statistic.
* **Paper under RH**. [Continuous interpolation and the triple-logarithmic window](Analysis/FMZShiftTwoWindow.md) and [Chebyshev compression to shrinking gaps](Analysis/FMZShiftTwoShrinking.md). The analytic estimates are not Lean declarations. The strict sign remains open.
