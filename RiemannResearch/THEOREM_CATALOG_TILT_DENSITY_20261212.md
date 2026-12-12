# A moving variance peak and the cost of removing exceptional copies

**12 December 2026.** The [passage argument](REFLECTED_PASSAGE_TILT.md) and [horizontal comparisons](HORIZONTAL_DIFFERENCE_DETECTORS.md) both keep the multiplicity of every actual zero. A normalized negligible exceptional set may still contain the first off-line pair. The high-tilt estimate needed to exclude this remains open.

## The finite partition function

All four modules below use the actual cubic-mesh reflected passage, either row order and eventually positive row counts. Limits that recover every fixed displacement use row counts tending to infinity.

* [ReflectedPassageVariance](Analysis/ReflectedPassageVariance.lean) proves the centered variance formula, the derivative of the tilted mean and continuity. The results on a rational witness are `rational_variance_lower`, `eventually_rational_variance_spike` and `rational_variance_iff_RH`. The witness may move with height.
* [ReflectedPassageGrid](Analysis/ReflectedPassageGrid.lean) bounds the change under a unit increment using the old mean as a trial value. The criterion `integer_variance_iff_RH` needs only logarithmically many integer tilts at each test height, for each fixed outer multiplier.
* [ReflectedPassageHankel](Analysis/ReflectedPassageHankel.lean) proves `edgeHankelGap_eq_pair`, `edgeTiltVariance_eq_pair`, `edgeHankelGap_sandwich` and `integer_hankel_iff_RH`. The normalized determinant of a positive exponential partition is nonnegative by construction. Its size matters. This is a different determinant from the signed two-scale prime test.
* [ReflectedPassageEndpoints](Analysis/ReflectedPassageEndpoints.lean) proves `edgeTiltVariance_bounds`, `edgeTiltVariance_ingham` and `edgeTiltVariance_large_tilt`. Checking the two endpoints separately will not suffice to rule out a moving peak.

## Count estimates

[HorizontalExponentialDetector](Analysis/HorizontalExponentialDetector.lean) proves the finite level bound, geometric tail summation and the integer optimum in `cutCost_step` and `cutCost_min`. Its deletion estimates `masked_exp_rate`, `omitted_exp_rate`, `selberg_exp_rate` and `ingham_exp_rate` require the translated count tail. The Selberg result also keeps its slope and density input explicit. The Ingham count comes from the existing actual-zero estimate.

[DyadicArgumentCountTail](Analysis/DyadicArgumentCountTail.lean) transfers one dyadic argument-increment bound to the whole prefix and all smaller widths by `DyadicArgumentTail.exp_prefix` and `DyadicArgumentTail.all_widths`. It keeps the exponential rate. [DyadicArgumentTailInputs](Analysis/DyadicArgumentTailInputs.lean) gives the almost-everywhere normalization and the moment route through `argument_tail_of_moments`, `count_tail_of_dyadic_upper`, `count_tail_of_selberg` and `count_tail_of_tsang`. These statements preserve their analytic input assumptions. The direct tail input is compared with Simonič, Trudgian and Turnage-Butterbaugh, §5, Lemma 8 in the linked note.

[SharpFujiiDeletion](Analysis/SharpFujiiDeletion.lean) proves the pointwise and integrated power bounds, `Masked.cubic`, `cubic_coefficient_floor`, `Masked.sharp_rate` and `eventually_omitted_sharp`. The [direct deletion argument](SHARP_FUJII_DELETION.md) gives the sharp constant for arbitrary occupancy patterns and states the dyadic moment hypothesis. The analytic Fujii moment estimate is an input.

## Further analytic estimates

The [combined density bound](TiltDensityProfile.md) uses different published exponents on different strips and a near-unity bound for the endpoint. The [Fisher-zero calculation](FisherZeros.md) gives a quantitative consequence for the complex partition. Neither is counted among the formally checked declarations.

## Short Gaussian sign test

[LinearPowerDefect](Analysis/LinearPowerDefect.lean) proves `linear_power_defect`. For $N$ atoms with maximum radius $R\ge3$, let the measured real readings differ from twice the real part of the power sum by at most one through $256N$. There is an $m$ with $1\le m<128N$ for which the measured square minus the doubled reading exceeds $R^{2m}/50$. This is the quantitative corollary of [the finite argument](ShortDeterminantHorizon.md). The proof controls even terms of the triangular sums at two lengths without forming all pair products.

[ShortHeatDeterminant](Analysis/ShortHeatDeterminant.lean) uses only $2m\le k^2$ in the sign test. The estimate $256N(2k)\le k^2$ holds eventually by `linear_count`. For the trace plus the half correction, `cofinal_short_trace_sign_iff_RH` is unconditional. For actual primes `rh_of_short_prime_sign` requires only the original `UniformComparison` and the cofinal arithmetic inequality. A unit residual already suffices for `shortBound_fails`. In the converse direction `cofinal_shortSign_iff_RH` uses `SquareComparison`, which carries the necessary half correction.

The closed strip test `cofinal_shortBound_iff` adds $e^{2bmk^4}/4$ to the normalized right side for a prescribed $b\ge0$. Equivalently the unnormalized right side $2E_m P_m$ in [the prime inequality](TwoScalePrimeSign.md) gains $e^{(1+2b)n+a/8}/4$ for $n=mk^4$, $a=mk^2$. This multiplication uses $R_m^2=e^{n+a/8}$ in the notation of that note.

## A single normalized comparison

[ReflectedPassageParticipation](Analysis/ReflectedPassageParticipation.lean) proves `edgeTiltMean_sq_le_participation`, `edgeUniformSquare_tendsto`, `edgeParticipation_atTop`, and `cofinal_edgeParticipation_iff_RH`. A single pair of partition sums at $t$ and $2t$ now suffices when $t/\log N\to\infty$. The cofinal test is $N Z(2t)\le 2 Z(t)^2$. See [Effective sample size](EffectiveSampleSize.md) for the stronger rate consequence, a paper proof using the fixed-abscissa Ingham tail.

## One sum of positive excesses

[HeatDefectMass](Analysis/HeatDefectMass.lean) avoids the half correction in the comparison premise. Let $B_m$ be any readings with a unit comparison on $1\le m\le k^2$, and form
$$
 A_k=\sum_{1\le m\le\lfloor k^2/2\rfloor}\max(0,B_m^2-B_{2m}).
$$
The declarations `defectMass_small` and `defectMass_large` give $A_k\le 3k^2/2$ eventually on RH and $A_k>e^{2bk^4}/4$ eventually for every $0<b<\beta-1/2$ witnessed by a fixed zero. The cofinal test is `cofinal_defectMass_iff_RH`. Its prime specialization `cofinal_prime_defectMass_iff_RH` uses `UniformComparison`. This permits positive errors in the sign at individual indices. The missing prime estimate is the bound on their sum.

[The sparse heat note](SparseHeat.md) gives a separate paper proof with fewer indices, a squared-defect aggregate, and a closed-strip inverse formula. It also explains the limitation of a purely dyadic list of powers.
