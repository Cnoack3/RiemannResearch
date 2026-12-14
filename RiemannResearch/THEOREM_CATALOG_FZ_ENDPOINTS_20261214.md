# Ford–Zaharescu endpoint estimates · 14 December 2026

Namespace `RiemannResearch.Analysis.FZInterval`. The [proof and research note](RH/FZEndpointEstimates.md) separates the checks from the proposed argument for the analytic inputs. The results concern the inclusive height cutoff and half-open arcs, with all zero occurrences counted. Each eventual statement is for real heights. The results below are ordered by their use for the prescribed-scale discrepancy problem.

| Priority | Declaration | Exact scope | Source |
| --- | --- | --- | --- |
| 1 | `prime_star_lower`, `prime_lp_lower` | Unconditional lower envelope at each reduced prime resonance, expressed by eventual strict lower thresholds. The sharp star constant is log p times arcsin of the radius divided by πq. | [FZPrimeScale](Analysis/FZPrimeScale.lean) |
| 2 | `prime_ac`, `flat_ac`, `ford_zaharescu_four` | Periodic complex absolutely continuous tests, conditional only on the logarithmic star estimate in the two arithmetic specializations. | [Arithmetic](Analysis/FZPrimeScale.lean) · [Transfer](Analysis/FZAbsoluteContinuity.lean) |
| 3 | `arcs_of_rare`, `fsz_of_rare`, `uniform_iff_rare` | A single length estimate gives the FSZ upper bound at the stated cost. The family of diagonal bounds is equivalent to uniform convergence for a smooth anchored profile. | [FZRareExcursions](Analysis/FZRareExcursions.lean) |
| 4 | `ac_of_ramps`, `fsz_of_ramps`, `uniform_of_ramps`, `prime_star_limit`, `flat_star_limit` | One-sided window tests suffice at the specified costs. The last two deductions require Conjecture A in the corresponding branch. | [FZEndpointBudget](Analysis/FZEndpointBudget.lean) |
| 5 | `smooth_decomposition`, `hlawka_of_endpoints`, `ac_of_endpoints` | Exact signed remainder and a sufficient pair of weighted endpoint and smoothing estimates. | [FZSmoothedEndpoints](Analysis/FZSmoothedEndpoints.lean) |
| 6 | `fixed_to_uniform`, `uniform_zero` | Pointwise rates, a uniform approximation and a restriction inequality imply uniform decay. The bounds on the actual approximants are separate analytic inputs. | [FZShiftUniformity](Analysis/FZShiftUniformity.lean) |
| 7 | `prime_profile`, `flat_profile`, `bias_bound`, `bias_attained` | Actual arithmetic Fourier coefficients via integer factorization, logarithmic primitive and exact norm. | [Arithmetic](Analysis/FZPrimeScale.lean) · [Primitive](Analysis/FZResonantPrimitive.lean) |
| 8 | `lp_lower`, `scaled_star_lower`, `continuous_test`, `primitive_wave`, `reading_ac` | General norming, centering, Fourier and integration by parts arguments. | [Lower envelope](Analysis/FZLowerEnvelope.lean) · [Weak limits](Analysis/FZWeakLimits.lean) · [Counts](Analysis/FZActualPrimitive.lean) |

## Outstanding estimates

1. Check the proposed fixed-scale mollifier argument and formalize the analytic hypotheses for `fixed_to_uniform`, then the localized weighted count `LocalMass` and the band-limited comparison `SmoothMajorant`. The resulting bound would suffice for all AC tests. The written argument is pending independent review.
2. Preserve the signed endpoint remainders to prove the one-threshold length estimate for the FSZ constant. Absolute bounds of order T alone are insufficient.
3. Prove the length estimates at arbitrarily small thresholds at each prescribed scale to obtain Conjecture A. No theorem in this package proves RH.
