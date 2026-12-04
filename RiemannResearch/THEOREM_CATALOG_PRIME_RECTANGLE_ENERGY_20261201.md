# Gaussian energy of the signed prime rectangle

## Established declarations

- `one_lt_im_of_positive_zero` proves the low-height exclusion by Euler–Maclaurin at shift one. `calibratedOccurrence_iff_primeRectangle_tests` therefore needs only a regular nonempty upper cutoff and an admissible lower endpoint for the two tests.
- `rawPower_singleton_prefix` identifies the raw energy with the projected count plus the unequal-height contribution and bounds this contribution by $1/8$ above calibration.
- `rawPower_tendsto_collision_of_critical` gives the finite limit for a critical-line prefix, including analytic repeats. `rawPower_atTop_of_offline` gives divergence at that same fixed height if the prefix contains an off-line root.
- `primeRectangle_fails_above_exception` propagates a positive-height exception to every later regular cutoff. At each such cutoff the contour energy eventually reaches or exceeds the threshold.
- `GaussianFourierEndpoint.parts_twice` retains the second-derivative integral, and `GaussianFourierEndpoint.transform_endpoint_error_le` gives the explicit inverse-square error for nonzero frequencies.
- `rightLandauLine_gaussian_energy_limit` evaluates the variance-normalized second moment on the right vertical side. The two endpoints contribute their squared logarithmic derivatives divided by $36\pi^2$.
- `exists_lower_cutoff_positive_right_energy` supplies a positive lower endpoint below every positive ordinate with a nonzero right-side coefficient.
- `primeRectangle_gaussian_energy_le` bounds the energy of the full rectangle by $2N(T)^2 e^{v/2}$.
- `primeRectangle_sub_truncated` gives the exact omitted signed series. `primeRectangle_truncation_lpNorm_le` bounds its Gaussian norm by the explicit radius, and `primeTruncationRadius_tendsto` proves convergence at every fixed scale.
- `finite_primeRectangle_certificate` transfers a strict finite inequality to the full contour energy. `primeRectangle_lt_iff_finite_certificate` also gives the converse at fixed height and precision. Taking the comparison level to be $N(T)+2$ gives the absolute occurrence test.

- `cofinal_finite_primeRectangle_iff_global` gives the same equivalence with RH and global simplicity using the nested finite certificates.

## One-prime polynomial weight

[PrimeBoundaryMask.lean](Analysis/PrimeBoundaryMask.lean) expands the squared cubic with roots at the two vertical radii and at one into seven same-prime harmonics. The real charge of each off-line mark in the critical strip is strictly positive. At either vertical edge the complex weight is bounded by an explicit constant times the square of the phase displacement from the cell center.

[PrimeBoundaryMaskPhase.lean](Analysis/PrimeBoundaryMaskPhase.lean) proves the second-order error from demodulating the real part of every harmonic. Its raw multiplicity-weighted cutoff mass is monotone and detects a single persistent off-line zero.

[PrimeBoundaryMaskContour.lean](Analysis/PrimeBoundaryMaskContour.lean) proves the signed weighted argument principle on the actual zeta rectangle, a joint logarithmic envelope from the left functional equation and the right Mangoldt series, and a quadratic bound on each entire vertical cell.

[PrimeBoundaryMaskMesh.lean](Analysis/PrimeBoundaryMaskMesh.lean) bounds the unnormalized difference between the cutoff charge and the complete signed horizontal sum for every regular height partition. With maximum half-width 1/T the unconditional discrepancy is at most D(1 + log T)/T, with D independent of the partition and T.

[PrimeBoundaryMaskAverage.lean](Analysis/PrimeBoundaryMaskAverage.lean) evaluates the centered phase integral and proves exact recovery of each real mark by dividing each harmonic coefficient by its sinc factor. The translated weight integrates separately to zero on the two vertical radii.

[PrimeBoundaryMaskSliding.lean](Analysis/PrimeBoundaryMaskSliding.lean) proves Fubini and center-variable integrability on all moving windows clipped against the original endpoints. The normalization preserves the full center in the two truncated cells.

[PrimeBoundaryMaskSlidingZeros.lean](Analysis/PrimeBoundaryMaskSlidingZeros.lean) proves that only finitely many translated zero heights can spoil endpoint regularity. The integral of the sliding analytic multiplicities equals the full unnormalized cutoff charge times the cell width.

[PrimeBoundaryMaskHorizontal.lean](Analysis/PrimeBoundaryMaskHorizontal.lean) proves exact cancellation of each averaged vertical side and integrability of the complete signed bottom-minus-top side. At every regular height its complex average equals the real unnormalized cutoff mass increment. For each prime p the cofinal signed upper bound with h = 1/(12 log p) is equivalent to RH. A common positive empty cutoff below 1 works for all primes. Its integrand agrees almost everywhere with all seven original Landau corrections at log(pᵏ).

[PrimeBoundaryMaskHarmonics.lean](Analysis/PrimeBoundaryMaskHarmonics.lean) identifies the interior horizontal correction with the original bottom-minus-top Landau integrals at zero and at log(p), …, log(p⁶), with every signed coefficient and center phase explicit.

[PrimeBoundaryMaskEnergy.lean](Analysis/PrimeBoundaryMaskEnergy.lean) gives explicit pointwise quadratic bounds and the exact hyperbolic identity produced by reflecting all actual zero marks. The reflected lower coefficient at a prime p is (log p)²(p−1)⁴(p+1)²/p³, multiplying the entire horizontal displacement energy. Each mark is bounded by exp(3u) u² d² exp(4u|d|).

[PrimeBoundaryMaskCauchyBound.lean](Analysis/PrimeBoundaryMaskCauchyBound.lean) proves that each fixed-prime cutoff divided by height is O((log log T)²/log T). For all sufficiently large T and 64 log p log log T ≤ log T it gives the uniform raw bound 2048 K p³(log p)² T (log log T)²/log T. These deductions use the repository’s proved actual-zeta Cauchy density estimate. The same upper bound controls the complete deterministic horizontal mesh after adding its reciprocal-width error.

[PrimeBoundaryMaskConcentration.lean](Analysis/PrimeBoundaryMaskConcentration.lean) proves exact telescoping and a threshold-count bound on any finite family of regular unit windows. The full unnormalized signed horizontal average becomes arbitrarily small on cofinal moving unit windows using the proved actual-zeta Cauchy density, with no Selberg premise.

## Open arithmetic estimate

The previously proved `cofinal_primeRectangle_gaussian_iff_global` requires arbitrarily large regular endpoints $T$, each admitting arbitrarily large precisions $a$ with signed energy below $N(T)+2$. The truncation bound allows $X$ to depend on $T$ and $a$. The norm of the finite prime sum together with the three signed boundary sides still requires a cofinal estimate.

Source of the estimates and their intended application is the user-provided fixed-height contour calculation.
