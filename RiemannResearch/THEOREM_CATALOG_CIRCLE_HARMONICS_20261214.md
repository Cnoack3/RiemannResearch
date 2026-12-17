# Horizontal transfer for every circle harmonic

All zero sums use the inclusive height cutoff with analytic multiplicity. The [proof and notation](RH/HorizontalTransferExceptionalDimension.md) include the distinction between a prescribed scale and the complement of a Hausdorff exceptional set.

## Midpoint and exact transfer · 17 December

[OrbitHorizontalReadout](Analysis/OrbitHorizontalReadout.lean) proves the signed identity
`rotatedReading_eq` at any center. For |u| T ≤ 2a < π, `midpoint_sandwich` puts
the real reading between cos(a) u² E(T)/2 and the norm of the raw discrepancy.
`rh_iff_midpoint` tests a one-sided o(u²) bound at one freely chosen nonzero
frequency per cofinal height. `rh_iff_one_frequency` uses a fixed nonzero
frequency and exact equality at every positive cutoff. Both are equivalences.

Assuming RH, `weighted_transfer_of_rh` identifies the raw sums for **arbitrary**
complex weights. `all_bands_of_rh` has no scale exception for the difference.
`boundary_of_rh` gives boundary escape and `common_endpoint_of_rh` gives
dimension zero for a common exceptional set for both individual sums on the
exact nonzero band. This gives no individual convergence conclusion for a
prescribed scale in that set.

## Results in order of importance

| Priority | Declaration | Conclusion | Evidence |
|---|---|---|---|
| 1 | [common_harmonic_set](Analysis/HarmonicEndpointJumps.lean) and [all_circle_harmonics](Analysis/CircleHarmonicLimits.lean) | A common exceptional set of dimension at most 32447/56947. Outside it the horizontal error and both individual normalized sums converge uniformly on nonzero integer harmonics for every diverging surplus. The ordinary sum also converges on the exact band. | Conditional research reduction using the five inputs below |
| 2 | [escape_of_one_scale and endpoint_dichotomy](Analysis/HarmonicEndpointJumps.lean) | Even one positive scale with exact-cutoff convergence at all real heights forces every fixed additional R/log T strip beyond the stated boundary to be eventually empty. This is also sufficient outside the exceptional set. | Necessity unconditional as an implication. Sufficiency uses the central and outer estimates. |
| 3 | [ordinate_exceptional_zero](Analysis/CircleHarmonicLimits.lean) | The ordinary ordinate sum divided by T vanishes uniformly on all nonzero harmonics at the exact Bellotti-shaped cutoff outside a set of Hausdorff dimension zero. Only the explicit function defining the cutoff is used. | Unconditional |
| 4 | [endpoint_iff and thin_limit](Analysis/HarmonicCutoffTransfer.lean) | At the full cutoff it suffices and is necessary to control the signed list with nearest-edge distance at most w + log log T / log T. The same localization holds with any fixed multiple M w for M > 1. | Conditional via sharp_harmonic_transfer |
| 5 | [ingham_central_transfer](Analysis/HarmonicCutoffTransfer.lean) | For distance at least 13/60 from either edge, the signed correction vanishes uniformly outside dimension at most 731/1095. | Unconditional |
| 6 | [loglog_beyond_two](Analysis/HarmonicEdgeList.lean) and [fixed_extension](Analysis/CircleHarmonicLimits.lean) | With surplus log log T the cutoff minus twice log T tends to infinity. Hence the transfer includes every fixed additive extension of twice log T. | The cutoff calculation is unconditional. Convergence uses the transfer theorem. |

## Open arithmetic inputs in Lean

| Input | Where it enters |
|---|---|
| [CentralFixedAbscissaDensity](Analysis/HarmonicCentralDiagonal.lean) | The six central exponents giving every saving strictly below 24500/56947 |
| [TaoBourgainFarDensityHypothesis](Analysis/ActualCriticalFarStrip.lean) | Uniform power margin on the compact outer strip |
| [HuxleyDensityHypothesis](Analysis/ActualHuxleyKorobovVinogradov.lean) | Moving abscissas from 7/8 to the bounded edge |
| [BellottiBoundedEdgeCount](Analysis/ActualBellottiCriticalWeight.lean) | Uniform cardinality at fixed multiples of w |
| [BellottiKorobovVinogradovNonvanishing](Analysis/ActualHuxleyKorobovVinogradov.lean) | Actual zero-free boundary, including absorption of the initial finite set |

The hypotheses are statements about zeros. No hypothesis specifies a block integral, a height maximum, the behavior at a circle scale, or an exceptional set. The following steps are verified internally.

- [HarmonicExponentialGram](Analysis/HarmonicExponentialGram.lean) proves the finite complex-exponential integral with an inverse-square gap bound by translating and averaging the interval.
- [HarmonicHeightBlocks](Analysis/HarmonicHeightBlocks.lean) represents actual real cutoffs by rank slots and controls values and derivatives via the Cauchy row bound.
- [HarmonicCentralLimit](Analysis/HarmonicCentralLimit.lean) converts a diagonal saving into the common scale bound using [all_prefixes_at_cutoff](Analysis/HarmonicCover.lean).
- [HarmonicEdgeList](Analysis/HarmonicEdgeList.lean) proves the middle-strip bound with decay exp(−R/100) at logarithmic distance R from the zero-free boundary.

The strengthened zero-free condition BoundaryEscape and full exact-cutoff cancellation remain open. The exceptional set may contain a chosen scale. These results do not establish RH.
