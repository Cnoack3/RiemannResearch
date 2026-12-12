# Gaussian growth, two-scale signs, horizontal differences and signed means

**12 December 2026.** All paths below are relative to this directory. The most economical real prime test to read first is the [two-limit determinant](FourPrimeReadings.md). Its [single-limit version](TwoScalePrimeSign.md) has a finite algebraic obstruction in Lean. The difficult remaining step is proving the determinant sign from prime information.

## Exact growth

[HeatPrimeGrowth](Analysis/HeatPrimeGrowth.lean) works with the same normalization as [the Gaussian test](HeatPrimeTest.md). Put $D=\sup|\beta-1/2|$. Each fixed positive-ordinate atom is eventually included. Its upper bound $\exp(Dk^4-k^2/16)$ absorbs the count even at the endpoint. Rescaling the atom first by $e^{-bk^4}$ exhibits a positive power exceeding the target scale for every $0\le b<D$.

* `trace_scale_upper`, `trace_scale_lower`, `trace_heatGrowth_tendsto` and `trace_heatGrowth_sub_tapered` need no prime comparison. The last statement holds for any sequence of test heights tending to infinity.
* For general observations, `reading_scale_upper`, `reading_scale_lower`, `reading_heatGrowth_tendsto` and `cofinal_reading_scale_iff` use a uniform residual at most $3/4$ on the block. This establishes a closed strip including its boundary.
* Under `UniformComparison`, `primeReading_heatGrowth_tendsto`, `cofinal_primeReading_scale_iff`, `primeReading_heatGrowth_zero_iff_RH`, `primeReading_heatPositiveGrowth_tendsto` and `primeReading_heatGrowth_sub_tapered` apply to actual finite prime readings. Replacing $\log\max(1,B)$ by $\log(1+[B]_+)$ costs at most $\log(2)/k^4$ after normalization.

## A determinant for the signed trace

[ConjugatePowerDefect](Analysis/ConjugatePowerDefect.lean) proves `products_identity` and `power_defect`. For $N$ complex inputs of maximum modulus greater than $100(N+1)$, one index $1\le m\le16N^2$ works for all perturbations of the real conjugate trace by at most one at $m,2m$. The square at the first index exceeds the second reading.

[TwoScalePrimeSign](Analysis/TwoScalePrimeSign.lean) proves the unconditional `cofinal_trace_twoScaleSign_iff_RH` for the real conjugate trace plus $1/2$. The general transfer uses `SquareComparison`, an error bound $1/16$ after the half correction over $1\le m\le2k^4$. The forward and reverse implications are `eventually_twoScaleSign_of_RH` and `twoScaleSign_fails`. The parameter-free algebra in `prime_sign_iff` gives the uncentered prime inequality in `cofinal_gaussian_prime_sign_iff_RH`. The latter requires the stated comparison. Its analytic proof is in [the sign note](TwoScalePrimeSign.md). The shorter [linear horizon](ShortDeterminantHorizon.md) is now formalized in [LinearPowerDefect](Analysis/LinearPowerDefect.lean). The [single-center derivative test](HeatDerivatives.md) remains a paper result.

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
