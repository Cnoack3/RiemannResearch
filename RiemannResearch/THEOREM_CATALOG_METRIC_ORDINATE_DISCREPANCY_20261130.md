# Metric interval discrepancy for actual zeta ordinates

## Prescribed moving frequencies and chronological pairing

For $h=\pi/|u|$ and $q=h\log T$, the actual cutoff uses one label per analytic multiplicity. The checked construction sorts within adjacent physical half-blocks and pads the shorter list at $h$. Its sum of rank distances equals the integral of the absolute prefix-count difference. [Sorted transport](Analysis/HalfBlockMatching.lean)

The finite matching has injective endpoint labels. `cutoffMatchingCost_eq_unused_add_errors` identifies its cost with the number of unused labels plus the sum of relative gap errors. The boundary estimate is uniform in the common origin. [Actual half-block transport](Analysis/ActualHalfBlockTransport.lean)

`fujiiCountVariance_of_argument`, `moving_chronological_matching`, and `moving_retained_halfTurns` derive the aggregate rate $b(q)=\sqrt{\log(2+q)}/q$ from Fujii’s argument-increment estimate. Trimming at $\sqrt{b(q)}$ bounds both the exceptional fraction and the largest retained relative error. `halfTurn_all_arcs_of_tsang` gives the uniform all-arc rate $\log(2+q)/q$ under Tsang’s quantitative increment theorem. These two arithmetic estimates enter as explicit hypotheses. [Moving half-turn theorems](Analysis/ActualChronologicalHalfTurn.lean)

## Metric interval discrepancy

The module [MetricOrdinateDiscrepancy.lean](Analysis/MetricOrdinateDiscrepancy.lean) uses the positive-height zeros of riemannZeta with their analytic multiplicities. The arc of origin u and length y has the half-open convention {αγ−u}<y. The cumulative signed error is centered at N(T)y.

* `ae_dyadic_maximal_square` proves a dimension-independent almost-everywhere estimate from an integrated dyadic square bound. The proof uses Markov's inequality, binary condensation and the first Borel–Cantelli lemma.
* `ae_dyadic_actual_arc_bound` and `ae_normalized_arc_bound` yield the actual-scale rate on all real heights of each sufficiently large block and all origins and arc lengths. Normalization uses the repository's unconditional lower bound for N(T).
* `ae_uniform_sharp_arc_error_sublinear` proves that the centered count is o(T) uniformly over sharp arcs for almost every scale under the same dyadic budget.

The specific analytic input is `HasDyadicMaximalMoment μ` on each restricted-volume interval of scales. Its [analytic proof](RH/MetricZetaOrdinateIntervalDiscrepancy.md) uses a microscopic zero-pair clustering estimate and real-line Carleson–Hunt. These analytic inputs remain open in Lean. A prescribed prime-log scale need not belong to the almost-everywhere set. The [joint Wasserstein derivation](RH/MetricZetaOrdinateJointWasserstein.md) gives an application on boxes of scale vectors.
