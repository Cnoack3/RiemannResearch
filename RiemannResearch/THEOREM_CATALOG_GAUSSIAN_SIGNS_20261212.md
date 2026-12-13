# Gaussian growth, two-scale signs, horizontal differences and signed means

**Updated 13 December 2026.** All paths below are relative to this directory. The first targets below use the fixed-slope comparison already proved in Lean. The prime difference and signed polynomial conditions are each equivalent to RH. Both arithmetic bounds remain open.

## Priority declarations

1. [RunIncrementSpectrum](Analysis/RunIncrementSpectrum.lean) proves `rise_trace_limit`, `prime_rise_small`, `rise_gaps_of_mode`, `sparse_rises_iff_rates`, `sparse_rises_through_204`, `SparseRises.lower_rate`, `SparseRises.rise_count`, `sparse_rises_iff_strip` and `sparse_rises_iff_RH`. For each slope $j$ use $j+1$ explicit progressions. The one-sided first-difference test at threshold $e^{H_n/j}$ holds unconditionally through slope 204. One successful slope controls the count at every fixed positive threshold through a prefix of lower slopes. **Open** for arbitrarily large slopes. See [the proof and next estimate](PRIME_FIRST_DIFFERENCES.md).
2. [RunIncrementBudget](Analysis/RunIncrementBudget.lean) proves `checkedBelow_evenGrid`, `band_of_checked`, `prime_difference_localization`, `rise_count_le`, `rise_count_of_checked` and `prime_rise_count`. At any fixed positive threshold the uniform asymptotic upper fraction of large rises is at most $2^{-(2^{199}-1)}$. The argument uses `largeSlope_dvd` and the height window proved within Lean.
3. [RunTrough](Analysis/RunTrough.lean) proves `leading_troughs` and `leading_test_budget`. A weighted cosine projection detects the equality case at the unit threshold. At most $j$ exceptional valuations suffice for any nonnegative leading rate. [RunVerifiedHeight](Analysis/RunVerifiedHeight.lean) supplies `rate_lt_of_checked` with a variable exponent.
4. [RunFiniteDifference](Analysis/RunFiniteDifference.lean) proves `runDifference_add`, `prime_difference_gaps`, `prime_difference_small`, `sparse_difference_iff_strip` and `sparse_difference_iff_RH`. At any fixed positive order and threshold, sparse upward differences on selected intervals detect the closed strip. **Open** even for first differences and threshold one. See the [prime and marked-edge note](PRIME_RUNS_MARKED_EDGE.md).
5. [IteratedHeatDeterminant](Analysis/IteratedHeatDeterminant.lean) proves `strip_of_triangle`, `IteratedBound.triangle`, `triangle_iff_strip` and `prime_triangle_iff_RH`. **Open** for the actual signed polynomial to stay below $J^2/2$ throughout $0<u\le1/9$ for cofinally many increments at cofinally many slopes. All powers on a selected block use the same increment.
6. [RunEdgeSecant](Analysis/RunEdgeSecant.lean) proves `edgeSecant_eq`, `edgeRelativeEntropy_nonneg`, `edgeRelativeEntropy_eq`, `edgeSecant_bounds`, `edgeSecant_ingham`, `edgeSecant_prime_limit`, `edgeRatio_prime_limit` and `edgeRatio_one_iff_RH`. The exact two-tilt ratio tends to the exponential of the prime exponent at superlogarithmic tilt. **Open** for its limit to equal one.

## Generating functions of first differences (13 December 2026)

[RunRiseRadius](Analysis/RunRiseRadius.lean) proves `rise_radius_lower`, `rise_radius_of_rates`, `rise_summable_of_radius`, `sparse_rises_of_term_test`, `wide_rises_iff_sparse`, `wide_rises_iff_term_test`, `wide_rises_through_204`, `wide_rises_iff_RH`, `sparse_of_unit_disk` and `unit_disk_iff_RH`. On the prescribed $j+1$ progressions the joint term test suffices. Cofinal open unit disks suffice even if the boundary is singular.

[GeometricPoles](Analysis/GeometricPoles.lean) proves `meromorphic`, `principal_part` and `cancellation`. [RunRiseGenerating](Analysis/RunRiseGenerating.lean) proves `riseRatio_norm`, `riseCoeff_eq`, `rise_remainder_radius`, `rise_meromorphic`, `rise_pole_test`, `rise_generating_hasSum` and `rise_generating_germ`. The complex amplitude includes both signs, multiplicities and the initial half-step.

[RunRiseBoundary](Analysis/RunRiseBoundary.lean) proves `CircleSuccess.term_test`, `log_circle_iff_rates`, `log_circle_iff_RH` and `rise_radius_through_202`. [RisePoleRadius](Analysis/RisePoleRadius.lean) proves `alias_balance` and `rise_radius_pole_iff`. [HalfStepAlias](Analysis/HalfStepAlias.lean) and [RiseVisibility](Analysis/RiseVisibility.lean) give `isolate`, `partner`, `half_period`, `group_zero_of_term_test` and `odd_partner`. [StrideParity](Analysis/StrideParity.lean) gives `odd_stride_step` and `stride_branching`. [RunRiseLogarithmic](Analysis/RunRiseLogarithmic.lean) gives `alias_capacity`, `family_term_iff_rates`, `log_term_iff_rates`, `log_radii_iff_sparse`, `log_radii_iff_RH`, `log_energy_closed_iff_RH` and `log_energy_open_iff_RH`. The first $\lceil\log_2 j\rceil$ tests suffice for $j\ge5$.

[PositiveTaylor](Analysis/PositiveTaylor.lean) proves `pringsheim` and `regular_iff`. [FiniteSquareTaylor](Analysis/FiniteSquareTaylor.lean) proves `square_radius`, `closed_interval_iff` and `open_interval_iff`. [RunRiseEnergy](Analysis/RunRiseEnergy.lean) gives `riseEnergy_eq`, `riseEnergy_closed_through_204`, `riseEnergy_closed_iff_RH` and `riseEnergy_open_iff_RH` for the actual finite readings.

[RunSelfAlias](Analysis/RunSelfAlias.lean) and [RunRiseDensity](Analysis/RunRiseDensity.lean) give `eventually_no_self`, `all_progressions_of_RH`, `successfulSlopes_bound`, `successfulSlopes_log_bound`, `successfulSlopes_density_zero` and `one_progression_iff_RH`. If RH fails, even allowing an arbitrary index at each slope gives at most $C+N(2\sqrt J)$ successful slopes through $J$ for the non-strict radius test.

[PrimeLogResolvent](Analysis/PrimeLogResolvent.lean) proves `higherPowerLog_summable`, `higherPowerLog_analytic`, `primeLogResolvent_eq` and `primeLogResolvent_meromorphic`. [PrimeHeatBranch](Analysis/PrimeHeatBranch.lean) and [PrimeHeatHarmonics](Analysis/PrimeHeatHarmonics.lean) give `inverseHeat_eq`, `inverseHeat_half`, `inverseHeat_one`, `inverseHeat_growth`, `inverseHeat_deriv_le`, `heatHarmonic_meromorphic`, `heatHarmonic_analytic`, `shiftedHeat_meromorphic`, `liftedPrimeSum_eq` and `sampledPrimeSum_meromorphic`. [RunPrimeTransform](Analysis/RunPrimeTransform.lean) proves `primeTransform_meromorphic` and `primeTransform_iff_full` for the prescribed half-step samples. **Open in Lean.** Identify the initial germ of the transform by the scalar integral and Poisson summation from the [supplement](PRIME_RISE_GENERATING_FUNCTIONS.md).

[RunThetaIntegral](Analysis/RunThetaIntegral.lean) proves `integral_tilted_heat`, `signedThetaIntegral_eq` and `signedTheta_boundary`. [RunRiseArithmetic](Analysis/RunRiseArithmetic.lean) proves `two_sample_coeff`, `two_sample_hasSum`, `prime_tail_radius`, `theta_iff_term` and `log_theta_iff_RH`. The full-line integral freezes the prime sum at the cutoff. **Open.** Prove a bound for the signed integral at scale $o(\exp((1/2+17/(16j))t))$ on the logarithmic family at arbitrarily large slopes.

## Quantitative marked prefactors (13 December 2026)

[The quantitative marked Airy supplement](MARKED_AIRY_PREFACTOR_BOUNDS.md) connects the two original commits through finite error certificates and exact secant cancellation.

* [RelativeLogError](Analysis/RelativeLogError.lean): `pos_of_abs_sub_le_half`, `abs_log_sub_le_two_mul_div`, `neg_log_sub_log_eq_neg_log_mul`, `centered_log_error_le`, `log_margin_nonneg`, and `exp_neg_log_margin_div` prove positivity and the explicit logarithmic constant two.
* [RunEdgeQuantitative](Analysis/RunEdgeQuantitative.lean): `markedEdgeCDF_sandwich`, `markedEdgeCDF_error`, `tiltedOriginCDF_prefactor_error`, `tiltedOriginCDF_centered_log_error`, `eventually_prefactor_error_ingham`, and both moving-limit theorems preserve the ordinary actual-ordinate error assumptions. `edgeCDFModulus_le` permits a Lipschitz modulus. The finite transport in [RunEdgeSurvivors](Analysis/RunEdgeSurvivors.lean) now permits any horizontal cutoff.
* [ActualZeroDensityFraction](Analysis/ActualZeroDensityFraction.lean): `ingham_fraction_kernel_identity`, `exceptional_fraction_ingham_sharp`, `ingham_fraction_kernel_curved`, and `exceptional_fraction_ingham_curved` retain the full checked Ingham logarithmic profile. `exceptional_fraction_selberg_uniform` and `exceptional_fraction_selberg_ingham` require the named Selberg density premise.
* [RunEdgeDensityPrefactor](Analysis/RunEdgeDensityPrefactor.lean) inserts the full Ingham profile, curved margin, and conditional minimum into simultaneous prefactor bounds for all tilts and admissible levels. `eventually_centered_log_error_ingham_curved` supplies the centered logarithmic estimate from the half-CDF condition. `edgeErrorBudget_log_margin_ratio` gives the exact relative budget when the margin is tuned to a moving CDF.
* [RunEdgePrefactorSecant](Analysis/RunEdgePrefactorSecant.lean): `rawEdgeSecant_eq`, `rawEdgeSecant_prime_limit`, `rawEdgeSecant_zero_iff_RH`, `rawEdgeSecant_ingham`, and `tiltedOriginCDF_ratio_one_iff_RH` remove the floor when survivors are supplied. `rawEdgeSecant_zero_iff_RH_of_ordinary_error` explicitly assembles the moving ordinary errors, field bound, exceptional fraction, positive reference CDF, and half-CDF budget. `rawEdgeSecant_reading_error` isolates independent observation errors from exact cancellation.
* [RunEdgeCoshBudget](Analysis/RunEdgeCoshBudget.lean) proves `reflected_step_sub_orbit`, `Cells.unit_passage_le_of_cell_bound`, `markedOriginScore_close_cosh` and `coshFieldBudget_quadratic`. The unit-duration estimate keeps the logarithm of the last included prime and the even amplitude, at every positive rank.
* [RunEdgeUniformTransfer](Analysis/RunEdgeUniformTransfer.lean) proves `edgeReadings_uniform` on arbitrary level sets and `markedEdgeCDF_compact_of_dense`, `edgeReadings_compact_of_dense` from fixed dense ordinary readings. The logarithmic bound uses a positive floor on the compact set.
* [RunEdgeAiryRate](Analysis/RunEdgeAiryRate.lean) gives the unconditional actual-to-grid comparison `marked_grid_cdf_band` and `ingham_transport_le_cubicRate`. The conditional `marked_airy_cosh_rate`, `marked_airy_curved_rate`, `marked_airy_selberg_ingham_rate`, `marked_airy_cubic_rate` and `marked_airy_moving` preserve the rate and the explicit inputs of `occurrenceCDF_uniform_rate`.
* [RunEdgeCofinalSecant](Analysis/RunEdgeCofinalSecant.lean) proves `edgeSecant_pressure_identity`, `edgeSecant_upper_error` and `edgeSecant_upper_prime_limit`. The error against the upper tilted mean is at most $\log N/b$ for $0\le a<b$. One strict lower-neighbor reading suffices in `rawEdgeSecant_upper_prime_limit`. The cofinal strip bound `primeTailExponent_le_of_cofinal_secants` and `cofinal_raw_secants_iff_RH` allow adaptive observation levels and both tilts.
* [RunEdgeExceptionalPartition](Analysis/RunEdgeExceptionalPartition.lean) gives `edgePartition_split`, `edgePartition_good_le`, `exceptionalPartition_zero_tilt`, `exceptionalPartition_anchor`, `primeTailExponent_le_of_exceptionalPartition` and `cofinal_exceptionalPartition_iff_RH`. A cofinal quadratic weight allowance at every fixed reciprocal slope on the Ingham exceptional set is equivalent to RH.
* [RunEdgeWeightedDensity](Analysis/RunEdgeWeightedDensity.lean) proves `ingham_tangent_gap`, `edge_moment_of_expTail` and `eventually_ingham_edge_moment` uniformly in the point of contact with the Ingham profile.
* [RunEdgeCoshContraction](Analysis/RunEdgeCoshContraction.lean) proves `cubic_origin_cosh`, `log_cosh_chord`, `passageDisplacement_chord` and `passageDisplacement_cosh_contraction`. The exact chord retains the included and omitted prime logarithms.
* [RunEdgeQuadraticWindow](Analysis/RunEdgeQuadraticWindow.lean) proves `eventually_edgePartition_chord`, `eventually_edgePartition_localized`, `eventually_edgePartition_quadratic_window` and `eventually_exceptionalPartition_quadratic`. The whole partition is at most $N^2\exp(-\log N/(4(H+1)))$ for $0\le b\le (4+3/H)\log N$, with $H$ the last included prime logarithm.
* [RunEdgeOuterCriterion](Analysis/RunEdgeOuterCriterion.lean) proves `eventually_outerSlope_inner`, `eventually_exceptionalPartition_violation`, `cofinal_outerSlope_iff_RH` and `eventually_edgeSecant_quadratic_window`. **Open** is the quadratic weight bound on the outer strips at arbitrarily small fixed widths. See [the proof and remaining estimate](MARKED_EXCEPTIONAL_WEIGHT.md).
* [RunEdgeInnerDensity](Analysis/RunEdgeInnerDensity.lean) proves `inner_geometric_identity`, `inner_le_of_weighted_tail` and `exceptionalPartition_le_of_weighted_tail`. **Conditional research reduction.** `eventually_inner_of_guthMaynard` and `inner_quadratic_of_guthMaynard` refine the inner strip using the published fixed-abscissa estimate. **Open in Lean** is `GuthMaynardDensityHypothesis`.

**Conditional research reduction.** The following inputs remain open.

1. **Open in Lean.** The direct compact theorem requires actual ordinary convergence on a dense set and continuity. The cubic rate route instead uses the checked actual-to-grid comparison plus `KMTTheoremOneAt μ rewardLaw`, `WienerOriginGUE K hK` and `MovingHermiteEdge F`. The moving logarithm needs a positive Airy value large relative to the error.
2. **Open in Lean.** The joint density minimum additionally needs `UniformSelbergDensity a`. The near-line moment for the full Conrey–Baluyot range remains a separate obligation. The curved Ingham estimates are unconditional.
3. **Open arithmetic problem.** Prove the cofinal secant inequality or the equivalent weighted exceptional-sum bound. Neither follows from the ordinary soft-edge estimate. The two RH equivalences themselves use no Airy assumption.

## Exact growth

[HeatPrimeGrowth](Analysis/HeatPrimeGrowth.lean) works with the same normalization as [the Gaussian test](HeatPrimeTest.md). Put $D=\sup|\beta-1/2|$. Each fixed positive-ordinate atom is eventually included. Its upper bound $\exp(Dk^4-k^2/16)$ absorbs the count even at the endpoint. Rescaling the atom first by $e^{-bk^4}$ exhibits a positive power exceeding the target scale for every $0\le b<D$.

* `trace_scale_upper`, `trace_scale_lower`, `trace_heatGrowth_tendsto` and `trace_heatGrowth_sub_tapered` need no prime comparison. The last statement holds for any sequence of test heights tending to infinity.
* For general observations, `reading_scale_upper`, `reading_scale_lower`, `reading_heatGrowth_tendsto` and `cofinal_reading_scale_iff` use a uniform residual at most $3/4$ on the block. This establishes a closed strip including its boundary.
* With `prime_uniformComparison` from [HeatMovingCenter](Analysis/HeatMovingCenter.lean), `primeReading_heatGrowth_tendsto`, `cofinal_primeReading_scale_iff`, `primeReading_heatGrowth_zero_iff_RH`, `primeReading_heatPositiveGrowth_tendsto` and `primeReading_heatGrowth_sub_tapered` apply to actual finite prime readings. Replacing $\log\max(1,B)$ by $\log(1+[B]_+)$ costs at most $\log(2)/k^4$ after normalization.

## A determinant for the signed trace

[ConjugatePowerDefect](Analysis/ConjugatePowerDefect.lean) proves `products_identity` and `power_defect`. For $N$ complex inputs of maximum modulus greater than $100(N+1)$, one index $1\le m\le16N^2$ works for all perturbations of the real conjugate trace by at most one at $m,2m$. The square at the first index exceeds the second reading.

[TwoScalePrimeSign](Analysis/TwoScalePrimeSign.lean) proves the unconditional `cofinal_trace_twoScaleSign_iff_RH` for the real conjugate trace plus $1/2$. The general transfer uses `SquareComparison`, an error bound $1/16$ after the half correction over $1\le m\le2k^4$. The forward and reverse implications are `eventually_twoScaleSign_of_RH` and `twoScaleSign_fails`. The parameter-free algebra in `prime_sign_iff` gives the uncentered prime inequality in `cofinal_gaussian_prime_sign_iff_RH`. The provider `prime_squareComparison` in [HeatMovingCenter](Analysis/HeatMovingCenter.lean) supplies its premise for the actual primes. See [the sign note](TwoScalePrimeSign.md). The shorter [linear horizon](ShortDeterminantHorizon.md) is now formalized in [LinearPowerDefect](Analysis/LinearPowerDefect.lean). The [single-center derivative test](HeatDerivatives.md) remains a paper result.

## What ordinate data cannot recover

[OrdinateDifferenceDetector](Analysis/OrdinateDifferenceDetector.lean) defines symmetric stochastic averaging using only ordinates. It proves `pair_horizontal_square`, `separated_bounds`, `separated_floor`, `frequently_separated_lt_one_iff_RH`, `separated_ingham` and `separated_selberg`. The last takes a uniform Selberg density of the indicated slope as input. The absolute threshold one is sharp for the example of a lone reflected pair.

[OrdinatePredictionLoss](Analysis/OrdinatePredictionLoss.lean) proves `predictionLoss_eq`, `predictionLoss_min`, `predictionLoss_small_iff_RH` and `predictionLoss_ingham`. An ordinate-only estimate of signed horizontal differences adds exactly the squared prediction norm to the zero predictor's error.

[OrdinateDifferenceBand](Analysis/OrdinateDifferenceBand.lean) proves `sameHeight_diagonal`, `innerPairs_split`, `criticalDensity_iff_separated` and `criticalDensity_iff_innerPairs`. The normalized statement concerns concentration on the line. Repeated critical roots still have zero horizontal separation.

## An independent route for each primitive character

The common [source and transform](Analysis/SignedPrimeCesaro.lean) use $a_n=\Lambda(n)-1$ for zeta and $a_n=\chi(n)\Lambda(n)$ for a nonprincipal character. Average the complex prefixes before taking absolute values. Write $A_n$ for that Cesàro mean. The finite formula `double_abel` retains both end terms. The analytic identities `product_identity`, `logDeriv_bound` and `finite_order` allow the same order argument for both sources.

The [endpoint module](Analysis/SignedPrimeCesaroEndpoint.lean) proves that at $\rho$ with $0<b=\Re\rho<1$,
$$
 \sum_{n=1}^N |A_n| n^{-b-1}\le B+c H_N \ \text{for all } N,\ c\ge0
 \quad\Longrightarrow\quad
 \operatorname{ord}_\rho L\le|\rho(\rho+1)|c .
$$
See `multiplicity_le_harmonic_slope` and `unbounded_harmonic_excess`. In particular the weighted series diverges at a zero of that real part. The estimate
$$
 \sum_{n=1}^N|A_n|=O_a(N^{1+a})\qquad\text{for every }a>1/2
$$
would prove RH or the corresponding individual character assertion, by `riemannHypothesis_of_mean_mass` or `character_critical_of_mean_mass`. It is open. The character implication is for each primitive conductor greater than one and uses the character's own reflection. No zeta criticality is assumed.

[PositiveLaplaceContinuation](Analysis/PositiveLaplaceContinuation.lean) proves `nonneg_on_segment`, `head_le_continuation` and `summable_of_real_continuation` for eventually nonnegative coefficients and nonnegative exponents. Local uniform convergence near the starting point and analytic continuation along a real segment give summability at the other end. This isolates one ingredient of [the sparse sign criterion](GaussianPrimeSign.md). The sampling contour in that note remains a paper argument.

## Sources

The linked notes contain analytic references, derivations and status boundaries. The algebraic work uses the finite Fejér argument in [DiskPowerDetection](Analysis/DiskPowerDetection.lean). The zeta and character estimates use their logarithmic derivatives and the actual occurrence counts. No spacing, pair-correlation, simplicity or edge-limit assumption is used in these reductions.

## Quantitative sign slack

[HeatDefectSlope](Analysis/HeatDefectSlope.lean) gives a closed-strip interpretation of the determinant test. For $b\ge0$, permit the extra allowance $e^{2bmk^4}/4$ in $B_m^2\le B_{2m}$. Then the cofinal block condition holds exactly when $D\le b$. This includes the endpoint $D=b$.

The zero-side theorem is `cofinal_trace_twoScaleBound_iff`. The prime theorem `cofinal_prime_twoScaleBound_iff` uses the same square comparison. In the obstruction direction one first rescales the atoms by $e^{-bk^4}$ and assigns the extra $1/4$ to the reading at $2m$. It fits inside the unit error budget for the finite power lemma.

## Determinants at the zero-count scale

See the [linear horizon supplement](ShortDeterminantHorizon.md) for the two variance arguments, normalizations and signed residual.

* [LinearPowerDefect](Analysis/LinearPowerDefect.lean) checks the paper constants in `normalized_defect` and `linear_power_defect`. The exact `even_square_identity` and the doubling deficit yield `triangular_defect`, `defect_of_budget`, `eight_defect` (normalized margin $5/(32N)$ before $8N$), `radius_defect`, `normalized_remainder_defect` and `paired_power_defect`. For $R\ge3s>0$ and errors at most $s^r$ on `ReadIndex`, some $m<10N$ has $P_m^2-P_{2m}>R^{2m}/8$. One can take $R$ equal to the maximal modulus. With the readings already fixed, the witness can depend on them.
* [ShortHeatDeterminant](Analysis/ShortHeatDeterminant.lean) gives `count_defect_at`, `count_defect_of_zero`, `strip_of_count_bound` and `cofinal_countBound_iff`. A normalized atom of modulus three beats the quarter allowance. The comparison and the bound need only hold on the same cofinal blocks. The converse uses the half-centered comparison through $r<20N(2k)$.
* [HeatDeterminantRate](Analysis/HeatDeterminantRate.lean) proves `logHorizon_bounds` for $c>10/\pi$, including 4. The determinant growth limit is unconditional for the corrected trace by `trace_determinantGrowth_tendsto`. For general readings `determinantGrowth_tendsto` uses `RateComparison`, and `block_determinantGrowth_tendsto` recovers the original block under unit error.
* [HeatDeterminantComparison](Analysis/HeatDeterminantComparison.lean) proves `residual_split`, `omitted_split`, `normalizedOmitted_bound` and `prime_rate_iff_contour`. The comparison at subexponential scale requires no independent prime-square asymptotic. The bounds for the omitted terms are uniform over all positive integral powers.

### Moving slopes and the prescribed increment (13 December 2026)

* [RunRectangle](Analysis/RunRectangle.lean) proves `strip_zero_of_ge_neg_half` and generalizes `runRectangle_identity` to an arbitrary regular height and a left edge in $[-1/2,0]$. [RunMovingBoundary](Analysis/RunMovingBoundary.lean) proves `heatLeft_logDeriv_bound`, `heatLeftWeight_integrable`, `runLeft_bound` and `runHorizontal_vanish` using the functional equation and the checked good heights.
* [RunGaussianTrace](Analysis/RunGaussianTrace.lean) proves `gaussianZeroWeight_summable`, `fullRunTrace_limit`, `fullRunTrace_bound`, `fullRunTrace_split`, `discarded_rate` and `discardedTrace_bound`. [RunMovingContour](Analysis/RunMovingContour.lean) proves `runRight_shift` and `runContourError_full` at every real center $h\ge j$ and integral slope $j\ge1$.
* [HeatMovingContour](Analysis/HeatMovingContour.lean) proves `heatPair_sum_eq_trace`, `contourResidual_identity`, `contourResidual_bound` and `contourResidual_exponential`. The bound $C_Ze^{-n/4}+C_Le^{-n}$ holds for all positive $k,m$ with $n=mk^4$. The constants in [§3](HeatPrimeTest.md) are independent of both indices. `contourRate_all` and `primeRate_all` cover every horizon. `prime_determinantGrowth_tendsto` and `cofinal_prime_defect_iff_RH` apply to the actual prime readings for $c>10/\pi$. The specialization `rh_of_logPrimeSign_four` uses `rh_of_contour_rate_and_sign` with the contour premise discharged.
* [HeatMovingCenter](Analysis/HeatMovingCenter.lean) proves `damped_full_deficit`, `runSquareError_uniform_bound`, `runSquareError_vanishes`, `centered_primeReading_limit`, `centered_primeReading_uniform`, `prime_squareComparison` and `prime_uniformComparison`. The half correction holds uniformly over all positive powers. `logPrimeSign_iff_RH` gives the exact sign equivalence for $c>10/\pi$, including `logPrimeSign_four_iff_RH`.

**Open arithmetic problem.** Establish `LogPrimeSign 4`. For arbitrarily large $k$, the same block must satisfy $G_m^2+G_{2m}\le2A_mG_m$ at every $1\le m\le\lfloor4k\log(2k)\rfloor$. The doubled reading is taken at the same $k$. Neither the exponential remainder estimate nor the exact equivalence establishes these signs.

## Determinants when the slope is fixed first

[IteratedHeatDeterminant](Analysis/IteratedHeatDeterminant.lean) uses the comparison from [RunPrimeCriterion](Analysis/RunPrimeCriterion.lean). The exact term is `iterated_prime_sign_iff_RH prime_comparison`. For arbitrarily large $k$ require arbitrarily large integers $H$ with the simultaneous uncentered prime inequalities at $1\le m\le\lfloor4k\log(2k)\rfloor$, slope $k^2$ and centers $mH$. This condition is equivalent to RH. The arithmetic inequalities remain **Open**. The quarter-slack analogue is `iterated_bound_iff_strip prime_comparison hb`.

The finite sum identity `truncatedTrace_powers` counts multiplicities. The discarded range $2k<\gamma\le2k^2$ decays by `truncatedTrace_tail` for each fixed $k$. The exact numerator in `block_prime_identity` retains the doubled reading. The [supplement](ShortDeterminantHorizon.md) records the Lean specialization. The moving-slope results above supply the separate comparison for the prescribed increment $H=k^4$.
