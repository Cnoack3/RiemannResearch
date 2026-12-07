# Theorem catalog: centered residue tails (2026-12-05)

## Status

**Established, unconditional arithmetic estimate.** The declarations below
use only positive conductors, finite sums, exact residue periodicity, the
Pareto weight, and ordinary Mathlib foundations. They do not assume RH, GUE,
PCC, or a zero-density hypothesis.

## Pairwise input

Module: `RH/CenteredResidueProductTail.lean`

- `centeredResidueProductDefect_period_sum_zero`: the exact mean of
  `centeredResidue d k * centeredResidue e k` over its lcm period is
  `(gcd(d,e)^2 - 1)/12`.
- `centeredResidueProductDefect_prefix_abs_le`: every shifted prefix reduces
  to the retained incomplete lcm-period remainder.
- `centeredResidueProductDefect_pareto_tail_abs_le`: the signed fluctuation
  beyond (H) is bounded by an explicit quantity divided by
  ((H+1)(H+2)).

## Finite-family assembly

Module: `RH/CenteredResidueCombinationTail.lean`

For a finite positive conductor set (S), real coefficients (c_d), and
(z_d(k)=operatorname{centeredResidue}(d,k)/d), put
[
F(k)=m-sum_{din S}c_d z_d(k).
]
The checked declarations establish:

- `centeredResidueCombinationSquareDefect_eq`: the exact signed expansion of
  (F(k)^2-M) into the linear centered term and every ordered pairwise
  covariance defect.
- `centeredResidueCombinationSquareDefect_prefix_abs_le`: a complete
  shifted-prefix bound with no dropped pair or boundary term.
- `centeredResidueCombinationSquareTail_eq_mean_add_defect`:
  [
  sum_{ige0}rac{F(H+1+i)^2}{(H+1+i)(H+2+i)}
  =rac{M}{H+1}+R_H.
  ]
- `centeredResidueCombinationDefectTail_abs_le` and
  `centeredResidueCombinationSquareTail_le`:
  [
  |R_H|lerac{B}{(H+1)(H+2)}
  ]
  for the explicit finite envelope (B) defined in the module.

## Raw finite-trial bridge

Module: `RH/FiniteResidueTrialTail.lean`

- `finiteResidueTrial_residual_eq_centeredCombination`: for raw
  coefficients `α d`, the residual
  `1 - ∑ d ∈ s, α d * residue d k` is exactly the centered combination with
  constant
  `1 - ∑ d ∈ s, α d * (d - 1) / 2` and normalized coefficient
  `c d = d * α d`.
- `finiteResidueTrialSquareTail_eq_centered`: the complete shifted raw
  square tail is exactly the centered-combination square tail.
- `finiteResidueTrialSquareTail_le`: the raw trial therefore inherits the
  exact covariance mean plus the explicit two-denominator signed-remainder
  envelope.
- `listResidueTrialValue_eq_rawValue_div`: the recursive integer
  `ResidueCeiling.rawValue` is exactly the finite raw trial after division by
  its positive common denominator.
- `listResidueTrialSquareTail_le`: integer coefficient lists inherit the
  signed-covariance tail certificate directly.

## RH consumer and remaining obligation

The immediate consumer is the reflected physical-cardinal criterion in
`RH/PhysicalCardinalResidueTrials.lean`. The infinite-tail argument for a
finite rational residue trial can now use exact covariance rather than the
global endpoint square. The remaining length-22 obligation is now the finite
certificate itself: check the candidate's head energy and exact centered
parameters, then verify its 22 reflected inequalities. No such length-22
certificate is asserted here.
