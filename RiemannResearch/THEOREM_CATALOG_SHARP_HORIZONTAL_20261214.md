# Sharp horizontal transfer and the energy profile

For the definitions and derivations see [the signed endpoint](RH/SignedHorizontalTransferSlopeTwo.md) and [the energy constants](RH/HorizontalTransferProfile.md). Here L is log T, and the count includes all analytic copies through height T.

| Priority | Declaration | Result and dependencies |
|---|---|---|
| 1 | [signed_transfer_two_log](Analysis/SharpHorizontalTransfer.lean) | One constant works for every real frequency with absolute value at most 2L, including zero. Uses only UniformSelbergDensity at any one positive slope. |
| 2 | [signed_landau_two_log](Analysis/SharpHorizontalTransfer.lean) | Unconditional signed Landau bound of order T L between 1 and 2L in absolute frequency, including both endpoints. |
| 3 | [signed_transfer_interior and signed_transfer_uniform_zero](Analysis/SharpHorizontalTransfer.lean) | A single positive Selberg slope suffices for the quadratic comparison through 2L − 2 log L and uniform convergence on every o(√L) window. |
| 4 | [lamzouri_horizontalEnergy_limsup_lt and lamzouri_sublog_transfer_limsup_lt](Analysis/LamzouriStopLossCertificate.lean) | Strict bounds 0.251275617 and 0.1256378085. Uses the full Montgomery–Taylor line proportion as a hypothesis, Conrey's fixed-strike profile and one positive Selberg slope. The finite numerical certificate is unconditional. |
| 5 | [smoothEulerSide_extended_band](Analysis/SmoothEulerTransfer.lean) | A kernel bounded by A T / (1 + T ∣v∣)² gives a right-side bound of order T L through 2L + 2 log L. The uncapped version is used below. |
| 6 | [averaged_rectangle and average_cutoff](Analysis/AveragedLandauRectangle.lean) | Exact signed identity for the actual moving rectangle and finite analytic copies. Zero mass cancels the fixed bottom and its residues. |
| 7 | [simple_pole_area](Analysis/PlanarPoleMajorant.lean) and [local_landau_majorant](Analysis/LocalLandauPoles.lean) | Integral at most 64 per occurrence on the open box of radii four. The actual partial fractions use the functional equation on the left. |
| 8 | [centeredTop_majorant and averaged_left_top](Analysis/AveragedLandauTop.lean) | Unconditional centered contour error of order exp(u/2) for u ≥ 2L with height density bounded by M/T. The proved Ingham bound supplies the fixed-strip input. |
| 9 | [averagedKernel_bound](Analysis/SmoothHeightKernel.lean) | Two derivatives of the rescaled test give kernel constant 8M, including zero frequency. |
| 10 | [smooth_landau_high and smooth_dyadic_uncentered](Analysis/SmoothHorizontalTransfer.lean) | Unconditional O(exp(∣u∣/2)) for every ∣u∣ ≥ 2L and the uncentered O(x) bound for x ≥ T². The fixed-test identity `dyadic_rectangle` needs no prime input. |
| 11 | [smooth_dyadic_transfer and smooth_orbit_transfer](Analysis/SmoothHorizontalTransfer.lean) | Conditional research reductions. The signed quadratic bound holds through 2L + 2 log L, with a weighted finite Fourier version uniform in the translate. Both require only one UniformSelbergDensity a with a positive. |

## Unconditional interval estimates

* [IntervalSelbergWeights](Analysis/IntervalSelbergWeights.lean) proves `weight_multiples`, `log_le_two_mass` and `mainTerm_exact` by finite Möbius inversion and the totient identity.
* [TranslatedIntervalSieve](Analysis/TranslatedIntervalSieve.lean) proves `interval_square_exact` with the signed endpoint remainder and bounds the absolute error by the fourth power of the sieve level.
* [MangoldtIntervalBound](Analysis/MangoldtIntervalBound.lean) proves `prime_power_fiber`, `interval_weighted_bound` and `mangoldt_short_interval`. The constant 130 holds for all admissible real centers and radii and every finite subset, including every power of a prime.
* [MangoldtLogWindows](Analysis/MangoldtLogWindows.lean) supplies `mangoldtShortIntervals : MangoldtShortIntervals` and discharges the logarithmic prime-window condition.

## Supporting estimates

* [SharpMovingLandau](Analysis/SharpMovingLandau.lean) retains the lower, left, top and right terms and the exact height correction. The right-side condition is automatic if exp(u/2) L ≤ T.
* [LogPrimeEdgeLayers](Analysis/LogPrimeEdgeLayers.lean) proves the finite geometric decomposition and a uniform bound on the moving vertical line, including exact resonances.
* [PRZZStopLossCertificate](Analysis/PRZZStopLossCertificate.lean) provides the reusable finite polylogarithm estimate fractionStopLoss_area_certificate and retains the PRZZ bounds.

The signed frequency estimate at 2L has size O(L). It gives neither pointwise decay there nor a uniform unsigned density estimate of slope two. The latter remains open in the growing transition region.

## Remaining obligations for the smooth comparison

* **Open in Lean** — supply `UniformSelbergDensity a` for some fixed positive a. The sharp low-frequency comparison uses it. The fixed threshold 3/4 in the averaged top estimate is already covered unconditionally.
* **Separate open problem** — unsigned density at slope two. The signed comparison retains cancellation between ordinates. The extended endpoint gives O(log T) after division by T, without pointwise decay or a new sharp-height endpoint.
