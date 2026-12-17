# Compact Orbit · 17 December 2026

The source of the record labels is the private Compact Orbit formalization desk.
All uses of RH in these additions are explicit. See also
[the circle catalog](THEOREM_CATALOG_CIRCLE_HARMONICS_20261214.md).

## Prescribed Gaussian prime blocks

[GaussianPrimeReflectedGap](Analysis/GaussianPrimeReflectedGap.lean) proves
`zero_remainder_product`, `height_sq_lower`, `reflected_height_sq_lower` and
`ordinate_sq_floor` without RH. In particular γ² ≥ 23/4 for every positive
zero. With RH, `primeReading_23` and `finite_primes_23` give rates 23/16 and
11/8 in the respective normalized and unnormalized exponents, starting at
k = 4. `block_total_23` sums the absolute errors with an exact geometric
endpoint. `centered_23` absorbs the constant for every smaller exponent.
`prescribed_stride_iff_rh` is an equivalence for an arbitrary positive
stride function on the specified sparse width.

## Pareto saturation · M02, A16, A17, A19, A33

[ParetoOrbitSaturation](CategoryTheory/ParetoOrbitSaturation.lean) identifies
the residual and screened vector under RH in `orbit_residual_zero` and
`orbit_screened_one`. The joint capacity, head cost and mixed capture
equalities in `orbit_saturation_iff` characterize RH even at one cutoff.
`scheduled_head_repair` allows any positive tolerance schedule.
`consecutive_leakage_sq` bounds the scaled leakage by 4/p in squared norm.
`orbit_block_zero` proves exact vanishing of both signed and restored blocks.
`diagonal_cross_gap` retains both squares and the screened term without RH.
`period_floor_of_rh` and `joint_finite_certificate` bound every common
period and every finite refinement with a common error tolerance.

## Counts, transport and Fourier tests · Z03, Z06, R01

[OrbitDyadicFourier](Analysis/OrbitDyadicFourier.lean) assumes RH throughout.
`orbit_inclusive_exact` and `orbit_window_exact` keep equality at the center.
`orbit_one_log` supplies the dyadic Ingham input. `orbit_horizontal_sum` and
`orbit_first_moment` remove horizontal cost in the dyadic transport test.
`orbit_box_modes` and `orbit_finite_test` give arbitrary inverse log powers
for both orientations in the box log(max(n,m)) ≤ log(T)/8 with an ℓ¹ cost.
`orbit_full_series` is the unrestricted weighted prime-torus estimate.
