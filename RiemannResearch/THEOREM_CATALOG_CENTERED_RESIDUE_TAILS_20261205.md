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

## Physical-site certificates

The [reproduction program](RH/PhysicalCardinalSiteWitnessReproduction.md)
generates the integer lists and exact bounds. The rank-64 trials use conductors 2 through 65. Each physical site from 12
through 25, and site 31, has an independently chosen integer coefficient list.
In `RH/RoundedResidueTrialEnergy.lean`, `trial_energy_eq_head_add_signed_tail`
is the exact norm decomposition. Each of the first 20,000 energy contributions
is rounded upward to a multiple of 10⁻¹². The remaining infinite sum uses
`listResidueTrialSquareTail_le`, including its Abel remainder.

`first_twenty_five_positive_from_sixty_four` gives strict section-coordinate
positivity for every rank at least 64 and every physical site from 1 through
25. `Rank64.site31_positive` handles the isolated site 31 at the same ranks.
At site 22 the complete energy is at most
114916461427690590386401 / 4000600020000000000000000, below 29/1000.

`ReflectedDual26.site26_reflected_threshold_lt_head` bounds the excess over
the reflected threshold from below by 1/25000 at site 26. It applies to
arbitrary real coefficients on conductors 2 through 65. The signed integer
dual on the first 2,000 sites checks all 64 residue moments. This proves that
25 is the largest contiguous prefix certifiable by these rank-64 reflected
tests. The sign of the rank-64 projection at 26 is a separate question.

For the normalized dual weights, the off-target moments satisfy
\(\sum_{1\le j\le 2000,\ j\ne26} z_j (j\bmod d)
=-2w(26)(26\bmod d)\) for every conductor in the dictionary.
The exact square-completion identity is `finite_reflected_dual_identity`.
After subtracting the reflected threshold, the finite head equals
\(\sum_{j\ne26}(2z_j-j(j+1)z_j^2)\) plus a sum of weighted squares,
with both sums restricted to the first 2,000 sites.

With rank 79 and head cutoff 40,000, a new witness at 26 gives
`Rank79.first_twenty_six_positive_from_seventy_nine`.

With rank 104 and the same head cutoff, the site-27 witness has the exact
complete-energy upper bound
873182735943843903619447 / 32002400040000000000000000,
which is strictly below 273/10000. Its reflected threshold is
2065324645980649 / 75600000000000000, strictly above 273/10000.
Consequently `Rank104.first_twenty_seven_positive_from_one_hundred_four`
proves strict section-coordinate positivity for every rank at least 104 and
every physical site from 1 through 27. No positivity of an entire finite
section is asserted; in particular the recorded negative value at
`U_11(9856)` is unaffected.

With rank 192 and head cutoff 160,000, the site-28 witness has the exact
complete-energy upper bound
28343374023681954003013037 /
1024019200080000000000000000,
which is strictly below 277/10000. Its reflected threshold is
32188049582978583 / 1160000000000000000, strictly above 277/10000.
Consequently
`Rank192.first_twenty_eight_positive_from_one_hundred_ninety_two`
proves strict section-coordinate positivity for every rank at least 192 and
every physical site from 1 through 28. This remains sitewise eventual
positivity, not positivity of an entire finite section; the negative value at
`U_11(9856)` remains part of the signed data.

At the same rank 192 and head cutoff 160,000, an independently optimized
site-29 witness has the exact complete-energy upper bound
5860646700936442680979859 /
170669866680000000000000000,
which is strictly below 7/200. Its reflected threshold is
1124326465368483 / 29000000000000000, strictly above 7/200.
Consequently
`Rank192Site29.first_twenty_nine_positive_from_one_hundred_ninety_two`
proves strict section-coordinate positivity for every rank at least 192 and
every physical site from 1 through 29. This is still a finite-prefix result,
and does not contradict or discard the negative value at `U_11(9856)`.

At the same rank 192 and head cutoff 160,000, an independently optimized
site-30 witness has the exact complete-energy upper bound
1084731964401439649897607 /
37926637040000000000000000,
which is strictly below 29/1000. Its reflected threshold is
274112559470644801 / 9300000000000000000, strictly above 29/1000.
Consequently
`Rank192Site30.first_thirty_positive_from_one_hundred_ninety_two`
proves strict section-coordinate positivity for every rank at least 192 and
every physical site from 1 through 30. This remains a finite-prefix theorem,
not a cofinal witness family; the negative value at `U_11(9856)` is retained.

The pre-existing exact rank-64 site-31 certificate now joins the rank-192
prefix: since rank at least 192 implies rank at least 64,
`Rank192Site32.first_thirty_one_positive_from_one_hundred_ninety_two`
proves positivity at every physical site from 1 through 31.

At rank 192 and head cutoff 160,000, the site-32 witness has exact
complete-energy upper bound
6912899696411773541872133 / 227559822240000000000000000,
strictly below 31/1000. Its reflected threshold is
326694288544019 / 9600000000000000, strictly above 31/1000.
Consequently
`Rank192Site32.first_thirty_two_positive_from_one_hundred_ninety_two`
proves strict section-coordinate positivity for every rank at least 192 and
every physical site from 1 through 32. This is still finite-prefix evidence;
the negative complete-period value at `U_11(9856)` remains unchanged.

## Conditional RH reduction

`riemannHypothesis_of_sitewise_reflected_trials` in
`RH/PhysicalCardinalResidueTrials.lean` allows the denominator, coefficients,
rank and energy allowance to depend on the site. A witness at a fixed site
certifies its sign at every sufficiently large projection rank.

**Open.** Construct such a witness for every positive physical site,
with ranks allowed to grow. The simultaneous length-22 test for a single
list is a different finite problem.
