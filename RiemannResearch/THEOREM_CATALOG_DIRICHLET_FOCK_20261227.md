# Dirichlet coherent Gram and a localized joint surplus

[Proof and application note](Analysis/DirichletFockKernel.md)

## Established declarations

* [DirichletFockKernel](Analysis/DirichletFockKernel.lean) constructs the character-weighted prime-power feature. `cross_apply` evaluates the quotient at every natural number. `coherent_inner` gives the actual L-series with different input levels and `coherent_L` gives its L-function form. `cross_eq_one_iff` detects equality of primitive sources by all their integer values. `same_level` removes common-level transports. `primitive_factor` and `conductor_bound` retain the explicit Euler correction and its norm bound.
* [DirichletFockScaling](Analysis/DirichletFockScaling.lean) gives `diag_inner`, `diag_norm`, `normalized_inner`, `principal_scaled`, `diag_scaled`, `normalizer_scaled`, `limit_of_scaled`, `block_limit` and `det_limit`. Use positive fixed levels, t = 2ε approaching zero through positive values and converging rescaled differences. The normalization uses the two original levels. The limiting determinant allows different levels and repeated labels.
* [LocalizedJointSurplus](Analysis/LocalizedJointSurplus.lean) proves `screen_error`, `joint_bounds`, `localized_bounds` and `localized_iff`. With the additional proper-prime-power filter and the localized zeta profile from `LocalizedTwins.all_jumps`, the actual joint surplus lies between twice the block count minus 1/(16X) and twice the count, eventually. Strict positivity is eventually equivalent to the existence of a twin start in that block. No RH input enters this estimate.

## Paper proofs and open obligations

The explicit uniform error inequalities, unrestricted conductor growth analysis, rank and spectral estimates, auxiliary Gauss compression and physical interpretation are paper arguments in the linked note. The determinant limit is a Lean statement for fixed finite arrays. Its proof makes no growing-dimensional assertion.

**Open TP-02.** Prove the cofinal one-sided estimate for the signed arithmetic correlation including the centers, proper prime powers and reading errors. Orthogonality of the unshifted coherent vectors does not imply this.

**Open TP-06.** Prove a strict surplus on arbitrarily large blocks for actual data. The localized bound retains the unknown twin count. It supplies no lower bound on that count and does not put the screened modulus-one observations into a primitive-only family.
