# Gap-four endpoint budgets

[MellinInverseSquare](Analysis/MellinInverseSquare.lean) gives
`gapFour_tail_algebra` and `gapFour_endpoint_log_budget` for TP-06 paper-238.
The first bounds the variance of the gap-four response. The second converts
the linear endpoint and logarithm bounds at positive `Y`.

`gapFour_endpoint_variance` bounds the finite response variance by its value
at `32/9` times an exponential. `gapFour_window_variance` gives the resulting
bound on the gap-four window, with exponent `-128(9Y/8-q)/(27Y)`.
The odd-binomial lift and cofinal positivity require separate inputs.
