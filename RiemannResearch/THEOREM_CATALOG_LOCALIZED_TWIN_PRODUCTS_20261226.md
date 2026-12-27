# Finite errors in two-site products

[LocalizedTwinProducts](Analysis/LocalizedTwinProducts.lean) bounds the
size of `properPowerCover B K` by `B*K`. Every `b^k ≤ Y` with `2 ≤ b,k`
belongs to the cover when `Y < (B+1)^2` and `Y < 2^(K+2)`.

`weighted_readings_to_two_site_cover` assumes unit-interval factors, an
absolute weight bound `M ≥ 0`, errors at most `e` at each site, and
agreement between the two pairs of target factors outside the appropriate
exceptions at `n` and `n+2`. It bounds the absolute signed error by
`|I| M (2e+e^2) + 2|C|M`. The finite estimates do not take zeta hypotheses.
The identification of the exception set for `Λ/log` remains separate.

For the centered correction in TP-02 paper 2162,
`centered_square_split_pointwise` separates the signed prime-square
contribution and both higher-power remainders. It requires the two
disjointness equalities on the first square and the shifted prime or square.
`centered_square_tail_bound` bounds the weighted remainder by M times the
sum of the two nonnegative tails, assuming the two centered factors
have absolute value at most one. The arithmetic disjointness proof and
the asymptotic estimate for the higher powers remain separate.
