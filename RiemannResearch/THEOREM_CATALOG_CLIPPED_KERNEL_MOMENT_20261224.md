# Clipped kernel moments in the simplicity test

[ClippedKernelMoment](Analysis/ClippedKernelMoment.lean) uses the namespace
`RiemannResearch.Analysis.ClippedKernelMoment`.

- `balance` assumes integrable real functions w and v with integrals 2L and
  L − E. For any real Y, the integral of max(Yw − v, 0) plus (1 − 2Y)L equals
  E plus the integral of max(v − Yw, 0).
- `defect_lt` gives E < B when the latter integral is positive and the left
  side of the balance is at most B.

Conditional research reduction for the zeta application. Open obligations
are the two moment evaluations with all occurrences retained, strict tail
positivity and an independent upper bound B = H⁻² along unbounded heights.
