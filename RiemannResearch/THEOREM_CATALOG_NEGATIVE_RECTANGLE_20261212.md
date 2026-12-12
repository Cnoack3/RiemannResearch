# First exit from a horizontal strip

## Established reductions

`Analysis/NegativeRectangleFirstExit.lean` works with the actual rectangular contour at frequency −u. Only the upward prime-power edge is truncated, at 4. The left and horizontal integrals remain signed. The exact omitted series is `markedPrimePrefix_sub_finite` in `FiniteMarkedPrimePrefix.lean`.

* `negative_landau_projection` projects the full multiplicity-weighted sum onto a prescribed phase.
* `first_exit_landau_floor` keeps the complete crossing fiber. Every member has the same phase after rotation. All earlier ordinates cost at most N(a) exp(θu) in total when a is the first crossing.
* `negative_rectangle_first_exit` gives an open interval of regular upper endpoints on which every sufficiently large u violates a fixed exponential upper bound.
* `negativeRectangleUpper_iff_strip` holds for every θ ≥ 0 and every prescribed sequence tending to positive infinity. Each interval and trial slope can use a different subsequence and different test heights.
* `negativeRectangleUpper_iff_RH` specializes this support theorem at θ = 0.

## Open arithmetic estimate

Show that for every interval above height one and every c > 0, some points of the interval at arbitrarily large indices n satisfy the bound exp(c uₙ) for the norm of the signed rectangle. A bound on the omitted prime powers alone cannot supply this. No spacing conjecture, multiplicity bound or density-one assertion is used. The boundary at height one uses the verified low-height exclusion in `PrimeContourGaussianOccurrence`.

The first obstruction persists in a fixed bounded height interval. Any approach that discards that interval by averaging over increasing heights needs a separate argument recovering it.

## Finite detection and counting

* `Analysis/DiskPowerDetection.lean` proves `kernel_identity`, `modulated_identity`, `total_identity`, `peak_lower`, `envelope_cost`, `constant_cost` and `one_sided_peak`. For N points in the closed disk, including a point of modulus one, some power m between 1 and 8N inclusive has real power sum strictly greater than 1/4. This follows by retaining the unshifted boundary term on both sides of the Fejér inequality. See Kadiri, Ng and Wong (2019), Theorem 2.2, for the modulation method.
* `Analysis/NegativeRectangleHorizon.lean` proves `eventually_strictTail_short_horizon` and `eventually_left_copies_short_horizon` for every fixed positive displacement. Eight times the exceptional count fits inside ⌊T exp(−√log T)⌋ for large T, with a threshold depending on that displacement. The proof uses the repository's Ingham estimate. The total-count companion `short_horizon_count_radius_div_sq_tendsto_zero` shows that many copies of N(T) plus the truncation error together cost o(T²).

The finite power and counting lemmas do not by themselves bound the contour.
