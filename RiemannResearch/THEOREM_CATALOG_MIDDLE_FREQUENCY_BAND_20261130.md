# Signed frequency bands for the middle inverse

[Lean declarations](Analysis/MiddleFrequencyBand.lean) · [Analytic proof](RH/MiddleMollifiedFrequencyBand.md)

## Exact identities

`flatTop_eq_one` and `flatTop_eq_zero` give the plateau and support of the two-triangle multiplier. `pairSum_split` preserves every signed real covariance term. `weighted_square_eq_pairSum` applies on any integration measure, including Lebesgue measure restricted to the physical height interval.

## Rational frequencies with bounded numerator–denominator product

`log_fraction_product_separation` bounds the log gap of two distinct fractions whose numerator–denominator products are at most $H$ by `Real.log (1 + 1 / H)` from below. `grouped_frequency_sampling_sq_le` groups repeated frequencies before applying the finite Cauchy–Schwarz inequality. Both are in [MiddleShiftMoment.lean](Analysis/MiddleShiftMoment.lean).

The [paper deduction for the actual inverse](RH/DyadicInverseDetectorEndpoint.md#absolute-contribution-at-bounded-reduced-numeratordenominator-product) gives an absolute $O_f(S)$ budget for all pairs with reduced numerator–denominator product at most $S\log S$. Its analytic coefficient estimates and Fourier sampling bound are paper results. **Open** is the one-sided upper bound for the remaining signed sum at full inverse length.

## Last-octave primes

The [prime-sector declarations](Analysis/ActualLastOctavePrimeMoment.lean) retain the ordered distinct-pair identity and bound its unweighted signed error by 52 times the sum of reciprocal local prime gaps. The full prime block has unweighted mean square $O(S/\log S)$. The physical mixed moment with weight clipped at $\log S$ is $O(S)$ unconditionally in Lean. For the original weight the contribution outside the positive joint excess is bounded by a linear term plus the mollified fourth moment.

The sharper unweighted signed estimate $O_f(S\log(2+\log S)/(\log S)^2)$ uses the shifted sieve in the [paper proof](RH/DyadicInverseDetectorEndpoint.md#distinct-primes-in-the-last-octave). **Open** is the linear upper bound for the positive joint excess of the actual prime block. The other inverse indices also enter the full moment.

## Joint moment on one residue class

Let `P` be a subset of the detector indices lying in one residue class modulo `h`.
For positive `g ≤ h` with `ij ≥ Sg` for every pair in `P`, `selected_fourth_of_residue_class`
bounds the fourth moment of the selected polynomial by `55/g` times the square of its
divisor-weighted coefficient energy. Squaring the polynomial sends every occupied
product into the same residue class. [Product-spacing estimate](Analysis/SparseMiddleDivisorEnergy.lean)

For the actual normalized bounded taper with fixed positive plateau exponent,
`actual_tapered_residue_middle_second` and `actual_tapered_residue_cross_packets` bound
the mixed second moment and the absolute value of the signed sum between distinct
packets by $C_{\lambda,\varepsilon} D S^{1/2+\varepsilon}|P|/\sqrt g$.
The latter holds for every partition of `P`. At $D\le S^{0.001}$, with indices
in $[S^{0.53},S]$, $h\ge S^{0.06}$, and $|P|\le S^{0.528}$,
`actual_tapered_middle_residue_power_saving` gives $O(S^{0.9994})$ for the joint moment.
**Open** is a uniform one-sided linear bound for the signed sum between packets
of the entire middle. [Actual mixed moments](Analysis/ActualSparseMiddleMixedMoment.lean)

## Conditional research reduction

`uniform_full_iff_remaining` transfers the uniform one-sided linear bound between the complete sum and the complementary mask given a linear absolute bound at each of the two triangular widths.

`packet_weighted_square_le` bounds the complete weighted square of any finite frequency packet of diameter at most half the outer width. Its inputs are an upper bound for the wide triangular sum and nonnegativity for the narrow triangular sum. `disjoint_packet_squares_le` adds these estimates and counts each coefficient energy once.

Open in Lean for the actual inverse are the two triangular analytic estimates proved in the linked note, including narrow nonnegativity, and the upper bound for the complementary signed pairs. The latter remains analytically open.

## A shorter test for joint large values

[Lean declarations](Analysis/DyadicInverseLogTransfer.lean) · [Half-plane calculation](RH/DyadicInverseLogTransfer.md)

`middle_mixed_excess_identity` separates the exact nonnegative residual of the strong moment. At level $z$, `middle_level_of_joint` and `jointMiddleSet_subset` isolate $XY>z$ with $X^4+Y^2<z^2$, where $X=|\zeta M|$ and $Y$ is the modulus of the middle inverse. The complementary exceedances are covered by the separate moments. `retained_middle_log`, `log_quartic_le_tangent` and `middleLogCost_le_of_mesh` bound the full logarithmic cost at $1\le V\le S^{b-1/2}$ by testing only through $S^{b-1/2}\sqrt{1+\log S}$ and applying the polynomial fourth-moment estimate.

**Conditional research reduction.** `compact_windows_of_middleLogCost`, `uniformSelbergDensity_two_of_tapered_log_mesh` and `uniformSelbergDensity_two_of_tapered_joint_mesh` assemble the count with the fixed tapered middle. **Open** is the restricted joint estimate for that polynomial. **Open in Lean** are the logarithmic contour comparison (paper proof linked above), the required physical marginal inputs for the joint version, and the far-strip input to this application. The strong moment and moving-endpoint saving remain open.
