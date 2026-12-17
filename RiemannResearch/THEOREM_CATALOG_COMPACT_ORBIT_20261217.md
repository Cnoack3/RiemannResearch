# Compact Orbit · 17 December 2026

The source of the record labels is the private Compact Orbit formalization desk.
All uses of RH in these additions are explicit. See also
[the circle catalog](THEOREM_CATALOG_CIRCLE_HARMONICS_20261214.md).

## Prescribed Gaussian prime blocks

[HurwitzBernoulliCells](Analysis/HurwitzBernoulliCells.lean) proves
`convex_cell_mean` and `power_cell_mean` for the two kernels b = t(1−t)
and b², with respective means 1/6 and 1/30. Twice integrating by parts
uses b² and b² + 2b³, whose values and first derivatives vanish at both
ends. For q > 0 and σ = Re(s) > −1, `norm_remainderIntegral_six` gives
‖R(q,s)‖ ≤ q^(−σ−1)/(6(σ+1)). The exact identity `signed_correction` is

    2 q^(−s−1)/(s+1) + 12 R(q,s) = (s+2)(s+3) F(q,s),

where F integrates the squared periodic kernel against x^(−s−4).
`norm_fourthIntegral_le` gives ‖F(q,s)‖ ≤ q^(−σ−3)/(30(σ+3)).

[GaussianPrimeReflectedGap](Analysis/GaussianPrimeReflectedGap.lean) uses
`zero_remainder_product` and reflection to prove `reflected_height_sq_lower`
and `ordinate_sq_floor` without RH. With δ = |β−1/2| the bound is
γ² ≥ 35/4 + 6δ − δ². Retaining the phase until the correction gives
`zero_fourth_product`, s(s−1)(s+1)F(1,s) = 2, after exact cancellation
of (s+2)(s+3). Thus `triple_norm_lower` gives |s(s−1)(s+1)| ≥ 60(β+3).
`ordinate_sq_oscillation` proves γ² > 34 without numerical zero data.

**Conditional on RH.** `primeReading_rate`, `finite_primes_rate` and
`block_total_rate` apply for k ≥ 2, 0 ≤ r ≤ 17/2 and 10r ≤ k².
The error exponents are −rw and x/2 − (r−1/16)w with the same prefactor
cancellationCost(r). The complete-block estimate retains the geometric
endpoint factor 1−Q^L for Q = exp(−r d k²), stride d and length L.

| Suffix | k from | r | r−1/16 |
| --- | ---: | ---: | ---: |
| `_23` | 4 | 23/16 | 11/8 |
| `_35` | 5 | 35/16 | 17/8 |
| `_oscillation` | 10 | 17/2 | 135/16 |

`centered_oscillation` absorbs the prefactor for each smaller exponent
simultaneously over every positive power. `prescribed_stride_rate_iff_rh`
is an equivalence for every fixed 0 < a < 17/2 and every prescribed
positive stride function. The complete blocks have width sparseWidth 1 A k
and need only occur cofinally. The implication to RH uses the existing
sparse deficit criterion. `prescribed_stride_iff_rh` specializes to a = 1.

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
