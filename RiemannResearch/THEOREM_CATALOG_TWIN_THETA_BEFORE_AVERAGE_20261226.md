# Mixed theta terms at a common source

[Lean declarations](Analysis/TwinThetaBeforeAverage.lean) · [Proof and analytic estimates](Analysis/TwinThetaBeforeAverage.md) · [Earlier determinant](THEOREM_CATALOG_TWIN_THETA_GRAM_20261222.md)

## Established finite comparisons

In `RiemannResearch.Analysis.TwinThetaBeforeAverage`, all estimates retain
the two labels on the same source unit until after phase multiplication.

- `diagonal`, `split_mixed`, `enclosure`, `positive_iff` separate the
  selected twin count and bound the signed error in terms of the actual
  number of unequal partners.
- `strict_details` identifies the original signed inequality with a strict
  Gram deficit at any valid finest modulus.
- `partner_step`, `other_card`, `endpoint_log`, `wave_close` give the
  two endpoint intervals, their size, and the Lipschitz bound.
- `three_moments` expands the signed filter at frequencies $0,t,2t$.
  `corner_iff` proves its positivity criterion for any physical gap $t$
  satisfying the explicit cost condition on that window.

## Paper results

Under RH one can use an actual pair of ordinates. For the original
coarse resolution a different nonnegative weight on actual ordinates
up to polylogarithmic height gives a signed approximation. Under
Dirichlet GRH the unequal contribution in an average over auxiliary
moduli has an explicit negative main term. The analytic applications
and the existence of suitable real zero data have not been Lean checked here.

## Conditional research reduction

`twins_of_corner` proves the implication from an unbounded sequence
of positive mixed sums satisfying the elementary size conditions.

**Open.** Find an independent lower bound giving that positivity.
The estimate for the unequal pairs alone is consistent with the
absence of selected twins. Ordinary twin infinitude does not require
the added inert and progression restrictions of this sufficient test.
