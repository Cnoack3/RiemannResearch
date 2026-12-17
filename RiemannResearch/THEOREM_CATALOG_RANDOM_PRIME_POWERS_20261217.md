# Random prime powers and the one-sided Möbius tail

Source: user-supplied *Random prime powers and zeta ordinates* (17 December 2026),
pp. 1–7. The four-prime example, triple bound and cofinal criterion extend that note.
No priority claim is intended. The hypotheses below are part of the statements.

## Established

[PrimePowerGeometricLaw](RH/PrimePowerGeometricLaw.lean) works in the reciprocal
coordinate u with reference measure u^(-1-σ) du. The coefficients in the
geometric expansion include the Jacobian and absorb the residual normalizer.

* `residual_unique`, `remove_sum`, `single_iff` and `ratio_iff` give exact
  pointwise density inversion and classify the base and parameter.
  `pair_iff` and `twoFactors_iff` prove the sharp two-factor inequality.
* `budget` controls the lower and upper profile after every step of a finite
  list and constructs the expansions when the weights sum to at most one.
  `peel_unique` proves uniqueness on the positive half-line.
* `inverse_pair`, `triple_nonneg`, `triple_235` and `every_triple` include
  the exceptional distinct triple 2,3,5. The sorted order in the last theorem
  specifies the order in which profiles are removed.
  `four_sign` gives -31/18150 at 1/6 for the ordered inverse at 2,3,5,11.
  `four_interval` extends this to a right interval and `four_impossible`
  rules out such a chain of nonnegative geometric profiles.
* `mark_tails` and `mark_law` give the decreasing conditional tails and an
  actual mass sequence of total one. `mark_recover` inverts the proposed
  count limit if it holds. `mellin_zeros` uses the existing fractional-part
  Mellin identity.

[ActualOrdinateAtomRecovery](Analysis/ActualOrdinateAtomRecovery.lean)
uses actual positive zero ordinates, with multiplicity. `atomKernel_bound`,
`atomKernel_limit`, `sample_identity` and `recover_atom` prove unconditional
recovery of each mass of a finite measure in logarithmic coordinates.
`phasePair_eq` and `recover_law` prove uniqueness for two-index observations
on any set with dense differences. The pair uses one integration variable.

[RemainderSampling](Analysis/RemainderSampling.lean) defines the raw sample
and Euler–Maclaurin error term. `rem_bound`, `summable_remainder` and
`scaled_error` control the remainder including its sum over the blocks.

[MobiusNegativeTail](RH/MobiusNegativeTail.lean) defines the signed fractional
profile and the negative tail (extended constantly below one).
`profile_bound`, `density_bound`, `integrable_negative` and
`negative_antitone` justify the positive tail integrals.
`abel_vanish` is the positive Abel limit. `square_factor` and
`simple_of_subquadratic` apply to the Riemann zeta function and allow a
single sequence of approaches to a zero. `total_variation` and
`vertical_bound` retain the factor two on the one-sided integral.

## Conditional research reductions and remaining inputs

[MobiusCofinalMoment](RH/MobiusCofinalMoment.lean) proves
`moment_continuation`, `moment_product`, `moment_bound`,
`simple_of_cofinal_moment` and `rh_simple_of_cofinal_moment`.
The last theorem needs only a positive sequence δ tending to zero with

* Open — `MomentFinite δ` at each member of the sequence, i.e. summability
  of |M(n)| n^(-3/2-δ) for n ≥ 1.
* Open — δ² times that sum tends to zero along the same sequence.

The conclusion is RH together with a nonzero derivative at every nontrivial
zero. It uses no a priori RH, simplicity or damped second-moment premise.

Other inputs in the seven-page note that these modules do not supply follow.

* Open — `expansion` at the sample and normalizing points for
  `raw_limit`, `scaled_iff` and `normalized_iff`. This is the block summation
  and continuation formula. The last theorem also requires a nonzero
  normalizing zeta value. Weak convergence of the probability laws is separate.
* Open — `MellinIdentities` for the actual density, comprising signed and
  initial-piece limits, integrability, the continued transform formula and
  the layer-cake identity. `endpoint_small` and `simple_of_endpoint`
  use these inputs. The latter assumes RH and `Endpoint negative`.
* Open — the bound D₋(A) = o(log A/A) even assuming RH. No simplicity
  assertion from RH alone is made. The analytic dyadic equivalence and moving-window lower bound in the
  companion note are separate from these Lean results.
* Open — measure-level factorization and the infinite product, the
  almost-sure count limit and conditional coupling, the every-tail sign
  theorem, both directions of the one-sided RH criterion, higher-order
  lower bounds, the actual difference-set density and interpolation rate.
