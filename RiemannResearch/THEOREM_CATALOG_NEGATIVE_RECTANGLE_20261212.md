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

## Short list with unrestricted exceptions

See [the count proof and open input](SHORT_POWER_EXCEPTIONS.md). The modules below refer to the same inclusive rectangle with upward cutoff four.

* [ShortPowerOverflow](Analysis/ShortPowerOverflow.lean) proves `powerReading_split`, `positivePowerMass_overflow_error`, `short_cap_cost` and `positivePowerMass_sub_overflow_tendsto`. The total normalized error of capping the individual exponential weights vanishes. The full signed overflow remains.
* [DiskPowerExceptions](Analysis/DiskPowerExceptions.lean) proves `complement_split`, `subset_sum_le` and `exceptional_power_budget`. The bound charges index count for the discarded powers. [NegativeRectangleHorizon](Analysis/NegativeRectangleHorizon.lean) retains the full Ingham exponent in `eventually_strictTail_power_saving`.
* [ShortPowerExceptions](Analysis/ShortPowerExceptions.lean) proves `short_exception_budget`, `eventually_many_short_exceedances`, `displacement_le_of_few_exceedances`, `positivePowerMass_of_few_exceedances` and `cofinal_relaxed_short_iff_RH`. The dichotomy follows from `positivePowerMass_div_sq_of_RH`, `positivePowerMass_div_sq_of_not_RH` and `positiveOverflowMass_div_sq_of_not_RH`. **Open** for the cofinal upper bound on the number of exceptional readings.

## First differences and strict records

[ShortPowerRecords](Analysis/ShortPowerRecords.lean) uses the general signed trace inequality `short_exception_budget_of_normalized` from ShortPowerExceptions. The exact `short_difference_identity` retains both Euler corrections. The unconditional `shortPositiveVariation_upper` leaves the upward variation of the signed overflow. Theorems `eventually_many_short_records`, `cofinal_short_records_iff_RH`, `positivePowerMass_of_few_short_increments` and `cofinal_shortPositiveVariation_iff_RH` show how to dispense with the absolute level. Each counted record must beat every earlier reading, including the reading at power zero. **Open** for the upper bound on the number of these records. [Proof](SHORT_POWER_EXCEPTIONS.md#first-differences-and-new-records)
