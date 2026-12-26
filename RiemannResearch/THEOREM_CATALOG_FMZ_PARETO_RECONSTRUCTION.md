# FMZ covariance and Chebyshev reconstruction

Module `RiemannResearch.Analysis.FMZParetoReconstruction`, namespace
`RiemannResearch.Analysis.FMZPareto`. Source: user-supplied September 16,
2026 manuscript on prime-power vector spaces and its December revision.

* `moment_exact` and `covariance_exact` keep the exact count and both empirical
  means. `centered_limit` and `polynomial_limit` give the actual signed
  rational FMZ limit with the Haar diagonal subtracted.
* `jump_limit`, `psi_limit` and `midpoint_limit` recover von Mangoldt,
  Chebyshev and half-jump values from the positive ordinates.
* `window_norm`, `decode_limit`, `energy_exact` and `energy_limit` encode
  the fixed-window Chebyshev discrepancy using the actual Haar Hilbert
  space and preserve the integrated within-cell defect.
* `near_ratio_cost` bounds the product of unequal positive words whose
  logarithmic ratio is at most R by 1/(4 R²) from below.

These are fixed-cutoff or finite statements without an RH or GUE premise.
Open here: the unrestricted microscopic signed prime-product limit.
The full GUE law does not follow from separation or fixed-word convergence.
