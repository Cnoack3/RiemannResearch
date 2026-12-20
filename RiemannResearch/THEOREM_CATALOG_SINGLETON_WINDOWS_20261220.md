# Singleton windows, ordinate determinants and the Pareto projection

[Proof, normalization and optimization](SINGLETON_WINDOWS_20261220.md)

## Established

* [SingletonOverlap.lean](Analysis/SingletonOverlap.lean) uses the positive-occurrence type, with every copy retained. The exact overlap identity retains the surplus from counts at least three. The weight comparison is valid at finite height, before any limiting estimate.
* [SingletonProfile.lean](Analysis/SingletonProfile.lean) proves a rational compact-frequency majorant for the unit triangular overlap, including its total mass, primitive and cost. The polynomial was selected numerically. Its certificate uses no floating point arithmetic.
* [FineSingleton.lean](Analysis/FineSingleton.lean) identifies simple copies with the cumulative simple critical zeros of Zeta23. Under RH, the singleton length divided by width and count exceeds 0.672501827 at every sufficiently large cutoff and all sufficiently fine positive widths depending on the cutoff.
* [OrdinateDeterminant.lean](Analysis/OrdinateDeterminant.lean) identifies the raw trace sample matrix as a Gram matrix. The determinant identity is also verified after normalization by the count. Its rank is the number of distinct positive heights. Under RH, cofinal strict determinant positivity is equivalent to simplicity of every positive nontrivial zero. No determinant positivity is asserted for the actual zeta samples.
* [FullLegalResidual.lean](RH/FullLegalResidual.lean) deduces the full and two-seed residual identities under RH for every vector in the Pareto Hilbert space. All signed finite sums of the full residual pairings vanish, at every cutoff.
* [SingletonTraceCharge.lean](Analysis/SingletonTraceCharge.lean) proves an arithmetic matrix score of at least 0.569339 times the actual dyadic count eventually. The finite cycle inequality controls two incident edges per label. The score bound has no RH or pair-limit hypothesis.

## Conditional research reduction

[SingletonOneSpacing.lean](Analysis/SingletonOneSpacing.lean) gives the exact rational lower bound and the consequences 59.5081289% and 40.65% for one mean spacing.

**Open Lean input** — `SingletonOverlap.ProfileLimit` suffices. The weaker one-sided `ReadingUpper nearTest cost` suffices as well. The original 40.65% follows even at the higher threshold 3187/2000 on pairs less than one spacing apart. The external analytic input is Montgomery’s restricted-support theorem under RH for one specified test, as in [Carneiro et al., equation (1.5)](https://arxiv.org/pdf/1406.5462#page=2). The finite overlap estimate and the small-width scan do not establish this limit. There is no assumption of simplicity, unrestricted pair correlation or GUE.

**Open Lean inputs for the second route** — the [trace argument](SINGLETON_WINDOWS_20261220.md) gives 42.5785% on paper. The following steps remain open in Lean.

* Open — identify the truncated occurrence Gram entries and their ordered adjacent edges under RH with the finite inequality in `cycle_charge`.
* Open — obtain the uniform taper approximation and the consecutive-gap charge majorization in the proof. The exact rational calculation in the note supplies an independent polynomial certificate.
* Open — transfer the consecutive overlaps to the singleton length and add the blocks at a common width.
