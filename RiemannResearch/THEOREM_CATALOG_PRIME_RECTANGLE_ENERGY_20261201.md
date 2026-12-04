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

## Open arithmetic estimate

The previously proved `cofinal_primeRectangle_gaussian_iff_global` requires arbitrarily large regular endpoints $T$, each admitting arbitrarily large precisions $a$ with signed energy below $N(T)+2$. The truncation bound allows $X$ to depend on $T$ and $a$. The norm of the finite prime sum together with the three signed boundary sides still requires a cofinal estimate.

Source of the estimates and their intended application is the user-provided fixed-height contour calculation.
