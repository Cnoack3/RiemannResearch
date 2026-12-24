# Shared-sample width in finite zeta simplicity tests

[SharedKernelSamples](Analysis/SharedKernelSamples.lean) uses the namespace
`RiemannResearch.Analysis.SharedKernelSamples`.

- `width_balance` gives the exact weighted energy less the shared-node width
  with both signed boundary terms, cell slack and overlap credit. All three
  sequences are real and the number of cells can be zero.
- `width_budget` bounds the width by ε times the weighted energy when
  u₀ = zₙ = 0, uᵢ₊₁ ≥ 0 and uᵢ + uᵢ₊₁ ≤ ε dᵢ at every cell i < n.
  The finite calculation requires no zeta hypothesis.
- `signed_endpoint_tail` gives finite summation by parts for arbitrary
  real sequences t and T and terminal coefficient B. It retains the initial
  term −t₀T₀, all signed differences and the final (tₙ+B)Tₙ₊₁.

Open. An independent bound for the analytic deficit along an unbounded
sequence of heights, retaining zero multiplicities, is still required.
