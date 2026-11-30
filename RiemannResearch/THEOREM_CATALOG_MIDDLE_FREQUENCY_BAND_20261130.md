# Signed frequency bands for the middle inverse

[Lean declarations](Analysis/MiddleFrequencyBand.lean) · [Analytic proof](RH/MiddleMollifiedFrequencyBand.md)

## Exact identities

`flatTop_eq_one` and `flatTop_eq_zero` give the plateau and support of the two-triangle multiplier. `pairSum_split` preserves every signed real covariance term. `weighted_square_eq_pairSum` applies on any integration measure, including Lebesgue measure restricted to the physical height interval.

## Conditional research reduction

`uniform_full_iff_remaining` transfers the uniform one-sided linear bound between the complete sum and the complementary mask given a linear absolute bound at each of the two triangular widths.

`packet_weighted_square_le` bounds the complete weighted square of any finite frequency packet of diameter at most half the outer width. Its inputs are an upper bound for the wide triangular sum and nonnegativity for the narrow triangular sum. `disjoint_packet_squares_le` adds these estimates and counts each coefficient energy once.

Open in Lean for the actual inverse are the two triangular analytic estimates proved in the linked note, including narrow nonnegativity, and the upper bound for the complementary signed pairs. The latter remains analytically open.
