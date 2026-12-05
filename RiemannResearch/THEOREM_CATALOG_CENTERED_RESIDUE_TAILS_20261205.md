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

## RH consumer and remaining obligation

The immediate consumer is the reflected physical-cardinal criterion in
`RH/PhysicalCardinalResidueTrials.lean`. The infinite-tail argument for a
finite rational residue trial can now use exact covariance rather than the
global endpoint square. The remaining length-22 obligation is computational:
supply an exact rational coefficient list, identify its constant (m) and
normalized coefficients (c_d), check its finite head energy, and verify the
22 reflected inequalities. No such length-22 certificate is asserted here.
