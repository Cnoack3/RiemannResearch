# TP-06 · Majority coefficients and separate Fourier errors

[Proof and scope](MELLIN_MAJORITY_PRECISION.md) ·
[Lean module](Analysis/MellinWindowCoefficients.lean) ·
namespace `RiemannResearch.Analysis.TwinMellinWindow`.

**Established finite results.** `majority_derivative` and `collected_powers`
give the monomial coefficients. `collectedMass_eq`, `collectedMass_eval`,
`collectedMass_step`, `collectedMass_bounds`, `central_square_bound` and
`collectedMass_square` control their exact absolute sum.
`majority_endpoint`, `majority_tail_bounds`, `majority_uniform`,
`majority_399` and `majorityEnergy_endpoint` give the small-response bounds.
`collected_box`, `collected_stability` and `joint_budget` include separate
errors in the power integrals. `collectedMass_growth`, `majorityCost_convex`
and `majorityCost_min` establish the adjacent-degree optimization rule.
`nontwin_response_cap`, `majority_hit_lower`, `majority_row_bound`,
`majority_empty_bound` and `collected_detection` give a finite equivalence
under explicit inequalities on the first moment and approximation errors.
`majority_contraction_lower`, `majority_adjacent_gain` and
`adjacent_extremizer` quantify the signed adjacent-degree test.

**Open.** Obtain an independent lower bound crossing the detector threshold
on arbitrarily large prime windows. No Hardy–Littlewood input is needed for
the finite results. The asymptotic degree comparisons are paper arguments.
