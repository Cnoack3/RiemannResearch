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
