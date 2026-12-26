# Alternating Gram tests and composite pairs

See [the arithmetic note](GUE_COMPOSITE_PAIRS.md), [CompositePairs](Analysis/CompositePairs.lean)
and [AlternatingBlock](Analysis/AlternatingBlock.lean). These results extend
[the earlier signed-moment argument](GUE_ALTERNATING_RESIDUAL.md).

## Established finite and analytic lemmas

In `RiemannResearch.Analysis.CompositePairs` the theorems `split_tail`,
`label_of_ne`, `vanishes_on_primes`, `no_common_divisor`, `separate` and
`at_most_two` give the finite Vaughan split and support restrictions.
`coprime_weight`, `shared_formula`, `residual_split`, `remove_low`,
`remove_powers`, `partition`, `original` and `decomposition` preserve the
ordered off-diagonal contributions. `parameters` checks the exponent inequalities.
`tail_one`, `large_lcm` and `pole_cancellation` give the high-divisor identity,
the coprime least-common-multiple bound and the exact value at one.
In `RiemannResearch.Analysis.AlternatingBlock`, `unit_peak`,
`block_integral` and `block_bound` prove the binomial averaging estimate
for an integrable signed weight on the unit interval.

## Conditional research reductions

- `CompositePairs.comparison` transfers four supplied estimates to the finite
  truncated target. **Open in Lean** are the arithmetic estimates for
  the kernel replacement, short row, proper powers and common factors.
  The paper arguments use RH and Dirichlet GRH.
- `AlternatingBlock.arithmetic_block` gives the eventual estimate on a
  common height subsequence from an integral limit. **Open in Lean**
  is the identification of subsequential limits for the arithmetic tests.
- **Open on paper and in Lean** is the individual one-sided bound (A)
  for the surviving coprime pairs. The block bound does not imply it.
