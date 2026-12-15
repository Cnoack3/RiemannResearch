# Fixed-fit adjacent-dilation cancellation

## Source

- Lean file: `RiemannResearch/RH/MixedPrimeCorrelationSeries.lean`
- Verification target: `//RiemannResearch/RH:MixedPrimeCorrelationSeries`
- Focused BuildBuddy verification:
  `https://app.buildbuddy.io/invocation/d6f84bff-dbec-4348-8baf-f55220823411`

## Kernel-checked declarations

- `fixedFitDilationPair` is the scalar pairing of the fixed finite fit
  `fixedTwoTrial B` with the `(m+1)`-st dilation of the mixed packet
  `ramanujanPacketHilbert q`.
- `fixed_fit_adjacent_telescoping` proves the exact translated-block identity
  [
  \sum_{j<N}(a_{M+j+1}-a_{M+j})=a_{M+N}-a_M.
  ]
- `fixed_fit_adjacent_tail_bound` proves that, when `q > 1` is mixed, there
  is `K >= 0` such that for every `M,N`,
  [
  \left|\sum_{j<N}(a_{M+j+1}-a_{M+j})\right|
  \le {K\lVert J_q\rVert\over M+N+1}
      +{K\lVert J_q\rVert\over M+1}.
  ]

The source contains a `#print axioms` guard. The theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`.

## Mathematical status

This is an unconditional obstruction, not a proof of RH. A fixed-fit positive
lower bound for successive signed dilation numerators cannot accumulate on
late blocks: the complete translated-block sum is controlled by two
`O(1/m)` endpoints. Therefore the candidate block-gain route must use the
change of the fitted cutoff itself, or a different arithmetic mechanism.

## Moving-fit correction (December 15, 2026)

The same Lean file now kernel-checks the exact correction created by a moving
cutoff `B : ℕ → ℕ`:

- `adjacentDilationNumerator_eq` identifies the signed centered-residual
  numerator with `log 2` times a fixed-fit pairing increment.
- `fixedFitDilationPair_update` identifies the change from cutoff `B` to
  cutoff `L` with the signed pairing against the projection layer
  `(P_L - P_B) J_2`.
- `moving_fit_adjacent_telescoping` is the discrete Abel identity separating
  endpoint terms from fit-update terms.
- `moving_fit_projection_correction` substitutes the exact projection-layer
  formula.
- `moving_adjacent_numerator_identity` gives, for `1 < q` and
  `¬ IsPrimePow q`,
  [
  \\sum_{j<N} A_{B_{M+j},q,M+j}
  =
  \\log 2\\,(F_{B_{M+N},q,M+N}-F_{B_M,q,M})
  +\\sum_{j<N}\\langle D_{M+j+2}J_q,
    (P_{B_{M+j+1}}-P_{B_{M+j}})J_2\\rangle.
  ]

Focused Bazel/BuildBuddy verification:
`https://app.buildbuddy.io/invocation/f07c5c9f-09ae-4314-b053-732ba1ab01f8`.

This is an unconditional exact reduction, not an RH proof. The remaining
arithmetic obligation is now precise: prove a sufficiently strong signed lower
bound for the projection-layer sum (including the harmonic denominator in
`adjacent_dilation_block_gain`). Orthogonality controls the layer energies,
but does not determine their signs against the changing dilations.
