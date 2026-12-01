# Signed frequency bands for the middle inverse

[Lean declarations](Analysis/MiddleFrequencyBand.lean) · [Analytic proof](RH/MiddleMollifiedFrequencyBand.md)

## Exact identities

`flatTop_eq_one` and `flatTop_eq_zero` give the plateau and support of the two-triangle multiplier. `pairSum_split` preserves every signed real covariance term. `weighted_square_eq_pairSum` applies on any integration measure, including Lebesgue measure restricted to the physical height interval.

## Rational frequencies with bounded numerator–denominator product

`log_fraction_product_separation` bounds the log gap of two distinct fractions whose numerator–denominator products are at most $H$ by `Real.log (1 + 1 / H)` from below. `grouped_frequency_sampling_sq_le` groups repeated frequencies before applying the finite Cauchy–Schwarz inequality. Both are in [MiddleShiftMoment.lean](Analysis/MiddleShiftMoment.lean).

The [paper deduction for the actual inverse](RH/DyadicInverseDetectorEndpoint.md#absolute-contribution-at-bounded-reduced-numeratordenominator-product) gives an absolute $O_f(S)$ budget for all pairs with reduced numerator–denominator product at most $S\log S$. Its analytic coefficient estimates and Fourier sampling bound are paper results. **Open** is the one-sided upper bound for the remaining signed sum at full inverse length.

## Conditional research reduction

`uniform_full_iff_remaining` transfers the uniform one-sided linear bound between the complete sum and the complementary mask given a linear absolute bound at each of the two triangular widths.

`packet_weighted_square_le` bounds the complete weighted square of any finite frequency packet of diameter at most half the outer width. Its inputs are an upper bound for the wide triangular sum and nonnegativity for the narrow triangular sum. `disjoint_packet_squares_le` adds these estimates and counts each coefficient energy once.

Open in Lean for the actual inverse are the two triangular analytic estimates proved in the linked note, including narrow nonnegativity, and the upper bound for the complementary signed pairs. The latter remains analytically open.
