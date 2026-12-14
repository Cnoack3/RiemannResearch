# Ford–Zaharescu weighted local mass · 14 December 2026

Namespace `RiemannResearch.Analysis.FZInterval`. See [the proof and remaining analytic obligations](RH/FZLocalMass.md). Every count uses actual occurrences and analytic multiplicity. The entries below are ordered by their relevance to the prescribed-scale problem.

| Priority | Declaration | Scope |
| --- | --- | --- |
| 1 | [localMass_iff_ingham_core](Analysis/FZCoreMass.lean) | Unconditional equivalence. Exactly one closed width $1/\log T$ suffices after truncating horizontal displacements. The inner bound remains open. |
| 2 | [ingham_exterior](Analysis/FZExteriorMass.lean) | Unconditional exponential tail for every real height $T\ge e$, every extra margin $g\ge0$ and fixed $0\le c<4/3$. |
| 3 | [localMass_of_weak_product](Analysis/FZWeakProduct.lean) | Conditional on sampled product bounds with log-bin counts $O(T e^{-bn})$ for $b>c\kappa$. No first moment or RH hypothesis. |
| 4 | [hlawka_of_weak_product and ac_of_weak_product](Analysis/FZWeakProduct.lean) | Also require the two-endpoint smoothing estimate at the same tilt. The latter requires a matching absolutely continuous profile and periodic AC test. |
| 5 | [diskCount_jensen](Analysis/FZMollifiedJensen.lean) | General disk inequality for the actual zeta product, including inner boundary multiplicities and the multiplier order. |
| 6 | [localMass_of_product](Analysis/FZProductControl.lean) | Strong first moment alternative with $c\kappa<1$. Large radii require no product control. |
| 7 | [localMass_iff_nine_eighths](Analysis/FZCoreMass.lean) | Smaller core conditional on the Conrey–Baluyot family at an interior slope. |

## Complete declaration index

- [FZExteriorMass](Analysis/FZExteriorMass.lean) — `exterior_identity`, `exterior_closed`, `exterior_scaled`, `radiusCut_cancel`, `ingham_exterior`, `selberg_exterior`.
- [FZCircleWindows](Analysis/FZCircleWindows.lean) — `offset_fract`, `offset_shift`, `coeff_id`, `coeff_nonneg`, `coeff_sum`, `cell_nonneg`, `soft_majorant`, `soft_of_cells`, `cell_le_soft`.
- [FZCoreMass](Analysis/FZCoreMass.lean) — `coreWeight_nonneg`, `tilt_split`, `soft_split`, `soft_exterior_le`, `localMass_of_core`, `core_of_localMass`, `localMass_iff_ingham_core`, `localMass_iff_one_log_core`, `localMass_iff_nine_eighths`.
- [FZMollifiedJensen](Analysis/FZMollifiedJensen.lean) — `diskCount_eq`, `order_finite`, `divisor_nat`, `product_order`, `diskCount_le_divisor`, `diskCount_jensen`.
- [FZJensenTube](Analysis/FZJensenTube.lean) — `diskTest_displacement`, `diskTest_tube_le`, `diskTest_count_le`, `diskTest_weighted`.
- [FZCoarseTube](Analysis/FZCoarseTube.lean) — `unit_count_le`, `tubeMass_unit`, `tubeMass_nonneg`, `uniform_tubeCost`.
- [FZLatticeMass](Analysis/FZLatticeMass.lean) — `node_witness`, `arc_le_lattice`, `coreMass_of_lattice`, `localMass_of_lattice`, `hlawka_of_lattice`.
- [FZProductControl](Analysis/FZProductControl.lean) — `tube_price`, `small_disk_test`, `lattice_of_paid`, `lattice_of_product`, `coreRadius_tendsto`, `localMass_of_product`, `hlawka_of_product`, `ac_of_product`.
- [FZWeakProduct](Analysis/FZWeakProduct.lean) — `logBand_sum`, `finite_exp_sum`, `band_price`, `weak_price`, `paid_of_weak`, `localMass_of_weak_product`, `hlawka_of_weak_product`, `ac_of_weak_product`.

## Next arithmetic work

Establish the two product estimates and decaying bin counts uniformly over the moving lattice shift, or bound the short core directly. The signed smooth majorant, the exceptional-length upper estimate and Conjecture A remain separate obligations.
