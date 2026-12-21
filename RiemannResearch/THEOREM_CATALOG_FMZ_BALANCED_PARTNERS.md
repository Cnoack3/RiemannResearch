# FMZ balanced partners

Module [FMZBalancedPartners](Analysis/FMZBalancedPartners.lean).
Namespace `RiemannResearch.Analysis.FMZPrimeBlocks.Balanced`.

## Established

- `flag_limit`, `joint`, `variance` give the fixed-modulus distribution,
  centered covariance and variance for an arbitrary escaping prime multiplier.
- `row_upper` and `sparse_row` bound prime starts of the form rs − h for every
  fixed positive h. The multiplier r may depend on the s interval.
- `sparse_rectangle` and `signed_rectangle` give vanishing normalized mass
  in two growing prime intervals, including uniformly bounded signed weights.
- `rectangle_le` and `competing` control the entire competing filter by domination.

## Open

The [growing factor range](Analysis/FMZBalancedPartners.md) uses a paper sieve
estimate. The complementary lower bound −1.3889628 remains open under RH.
