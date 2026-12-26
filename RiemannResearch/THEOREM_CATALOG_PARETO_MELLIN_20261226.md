# Pareto Fourier and the high-divisor alternating test

See [the argument](GUE_PARETO_MELLIN.md) and [the earlier comparison](GUE_COMPOSITE_PAIRS.md).
The following declarations are under RiemannResearch.Analysis.

## Established lemmas

- [ParetoStep](Analysis/ParetoStep.lean) proves `staircase` for the actual ray integral and finite positive labels, `unit_phase` and `phase_mul` for the real log-coordinate phases, and `inverse_product` and `inverse_estimate` for an integrable density. The last bound takes a uniform estimate on the twisted finite sum as input.
- [MobiusPairRegion](Analysis/MobiusPairRegion.lean) proves `split_pair` and `exact_split` for arbitrary ordered kernels, `outside_lcm` with integer thresholds, `flip`, `single_mobius` and `square_test` for the squarefree product, and `narrow_unique` for positive-gap pairs with the stated width condition.
- In the same namespace, `saves_region` and `saves_enlarged` certify the seven linear exponent inequalities from the paper, `remaining_size` bounds the exponents outside the cut, and `balanced_obstruction` bounds the maximum of two exponents from below at 9/8. None of these last lemmas estimates the actual trilinear sum.

## Conditional research reduction

`MobiusPairRegion.comparison` preserves the signs in the complementary sum up to the two supplied absolute errors. Its two domain-specific obligations are **Open in Lean**.

1. Compare the arithmetic test to the full high-divisor correlation with squarefree product. This includes the preceding paper's RH and GRH estimates and the square-divisor estimates in §6.
2. Bound the inner region on this support. This includes the Perron, Poisson, inverse Mellin, zero-frequency and external Pascadi trilinear estimates and the large square tail. The exponent checks alone do not discharge it.

**Open on paper and in Lean** is (A) for the surviving signed correlation, equivalently the weighted Möbius sum of §7 given the paper estimates. No pair-correlation extension or GUE claim follows from the checked declarations.
