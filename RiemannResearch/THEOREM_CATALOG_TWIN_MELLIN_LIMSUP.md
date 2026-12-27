# TP-06 · Mellin limsup and the size of a single witness

Source and proof are in [TwinMellinLimsup.lean](Analysis/TwinMellinLimsup.lean)
and the [mathematical note](Analysis/TwinMellinLimsup.md). This continues
Mixed paper-3101 and [TwinMellinMargin](THEOREM_CATALOG_TWIN_MELLIN_MARGIN.md).
All declarations below belong to `RiemannResearch.Analysis.TwinMellinMargin`.

## Unconditional theorems

- `factorial_exp_le`, `large_contribution` and `cofinal_large` give a lower
  bound of j√j/54 from one twin with j = ⌊log p⌋ ≥ 1.
- `robust_iff` allows an absolute error of j√j/216 in the combined finite
  sum and an acceptance threshold of j√j/108 at arbitrarily large orders.
- `ratio_balance`, `ratio_lower` and `cut_balance` retain the full signed
  terms. `cut_locate` takes a local threshold comparison and a local
  coefficient inequality and locates a twin in the original finite band.

## Conditional research reductions

- `finite_limit`, `infinite_limit` and `strict_iff` classify the extended
  limsup at −6/5. Open in Lean is the limit of `linearRatio` at 6/5.
  The infinite direction only needs an eventual upper bound.
- `pointwise_gain` and `pointwise_and_limit` distinguish eventual strict
  inequalities from strictness of a limsup. Open in Lean is the limit
  of `secondRatio` at −13/3.
- `easy_side` (c > 90/7) and `hard_side` (c < 90/7) use the limit of
  `thirdRatio` at 90/7. This is open in Lean. Theorems `second_limit`
  and `linear_limit` pass from this input to the first two limits.
  Section 4 of the note proves the analytic input on paper.

## Open arithmetic obligation

Show that the actual signed ratio crosses `cut 12` at arbitrarily large
orders, or prove the strict limsup independently. No such result is
asserted, even under RH and GRH. Section 5 is a paper limitation for
modified weights. It does not give a counterexample for the prime weights.
