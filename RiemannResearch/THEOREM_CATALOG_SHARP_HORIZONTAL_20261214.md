# Sharp horizontal transfer and the energy profile

For the definitions and derivations see [the signed endpoint](RH/SignedHorizontalTransferSlopeTwo.md) and [the energy constants](RH/HorizontalTransferProfile.md). Here L is log T, and the count includes all analytic copies through height T.

| Priority | Declaration | Result and dependencies |
|---|---|---|
| 1 | [signed_transfer_two_log](Analysis/SharpHorizontalTransfer.lean) | One constant works for every real frequency with absolute value at most 2L, including zero. Uses UniformSelbergDensity at any one positive slope and MangoldtShortIntervals. |
| 2 | [signed_landau_interior](Analysis/SharpHorizontalTransfer.lean) | Unconditional signed Landau bound of order T L between 1 and 2L − 2 log L in absolute frequency. |
| 3 | [signed_transfer_interior and signed_transfer_uniform_zero](Analysis/SharpHorizontalTransfer.lean) | A single positive Selberg slope suffices for the quadratic comparison through 2L − 2 log L and uniform convergence on every o(√L) window. |
| 4 | [lamzouri_horizontalEnergy_limsup_lt and lamzouri_sublog_transfer_limsup_lt](Analysis/LamzouriStopLossCertificate.lean) | Strict bounds 0.251275617 and 0.1256378085. Uses the full Montgomery–Taylor line proportion as a hypothesis, Conrey's fixed-strike profile and one positive Selberg slope. The finite numerical certificate is unconditional. |
| 5 | [smoothEulerSide_extended_band](Analysis/SmoothEulerTransfer.lean) | A kernel bounded by A T / (1 + T ∣v∣)² and the prime interval estimate give a right-side bound of order T L through 2L + 2 log L. The full smooth contour argument is on paper. |

## Supporting estimates

* [SharpMovingLandau](Analysis/SharpMovingLandau.lean) retains the lower, left, top and right terms and the exact height correction. The right-side condition is automatic if exp(u/2) L ≤ T.
* [LogPrimeEdgeLayers](Analysis/LogPrimeEdgeLayers.lean) proves the finite geometric decomposition and a uniform bound on the moving vertical line, including exact resonances.
* [MangoldtLogWindows](Analysis/MangoldtLogWindows.lean) converts a finite-subset estimate for Λ on intervals of radius h with h³ ≥ x into a uniform mass bound on the logarithmic windows. The deduction of the input from Brun–Titchmarsh and prime-power counting is on paper.
* [PRZZStopLossCertificate](Analysis/PRZZStopLossCertificate.lean) provides the reusable finite polylogarithm estimate fractionStopLoss_area_certificate and retains the PRZZ bounds.

The signed frequency estimate at 2L has size O(L). It gives neither pointwise decay there nor a uniform unsigned density estimate of slope two. The latter remains open in the growing transition region.
