# Mixed Dirichlet and Dedekind rows · 18 December 2026

Module `RiemannResearch.Analysis.CriticalLineFamilies` in the ArithmeticKPZ namespace.
See [The Critical Line](https://critical-line-kpz.dreamymeter1.chatgpt.site/grh.html#mixed).

## Proved locally with explicit inputs

* `mixed_lines_iff` identifies the mixed strip predicate with the conjunction of the primitive Dirichlet and continued Dedekind predicates. The latter uses the series only to the right of one.
* `TraceRow.unit_phase`, `wave_bound`, `profile_bound`, `profile_unit` and `profile_continuous` give continuous normalized rows with maximum at most A/(1+A) for absolute coefficient mass A. Labels may repeat.
* `mixed_band` and `mixed_speeds` give a mass in [1,2] and zero centered speeds under the shape and kernel measurability assumptions. Arbitrary time-dependent Boolean selections preserve the original weights.
* `family_tail` bounds the excess mass over a prefix of length N by 2⁻ᴺ for any sequence of [0,1]-valued rows. `family_heights` bounds both excess heights by log(1+2⁻ᴺ) for measurable masses with bounded-above kernel and integrable exponential. Lean row zero has weight 1/2.

## Open local integration

[External verification](https://math.mit.edu/~drew/erh/index.html) covers the openai/math declarations generalized_riemann_hypothesis and extended_riemann_hypothesis at 0a7d702ba75d. Their open-strip consequences remain explicit arguments here. This module does not import the external developments. It requires a summable coefficient family on labeled strip zeros and does not construct the enumeration, prove the counting estimates or construct the random kernels.
