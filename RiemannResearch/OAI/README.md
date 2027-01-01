# OpenAI finite comparison for the two-prime trace

These Lean sources adapt [OpenAI math, revision a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI)
under the [Apache License 2.0](LICENSE.md). The paths under this directory
correspond to paths under `lean/OAI/` at that revision. The upstream
proof is described in [The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026).

[Main.lean](NumberTheory/ExtendedRiemannHypothesis/Main.lean) combines the
prime excess, digit prime, arithmetic upper bound and gain lower bound proofs
for one finite comparison. The resulting pole-cleared Dedekind theorem
applies to every number field. The rational case supplies RH. The cyclotomic
cases give Dirichlet GRH through the local continuation and conductor adapters.

## Changes for this repository

* Import paths use the project prefix. Declaration names retain the upstream
  namespace. The upstream `autoImplicit` setting is explicit in each file.
* The target is Lean 4.33.0-rc2 with Mathlib
  `51e6992efd06126df61a496bebf8f49482a4e129`. The original uses 4.34.1.
  The port adjusts import paths, lemma names, proof steps and comments.
* [AngularWidth.lean](LinearAlgebra/SpectralBooks/AngularWidth.lean) retains
  only the Gaussian affine-isometry argument needed by the flat diagonal law.
  It avoids the sphere integration and perceptron dependencies.
* [SphereProjections.lean](LinearAlgebra/SpectralBooks/SphereProjections.lean)
  includes a specialization of the characteristic function identity from
  [Mathlib](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/MeasureTheory/Measure/CharacteristicFunction/Basic.lean),
  also under Apache 2.0.

[TwoPrimeZetaBound.lean](../Analysis/TwoPrimeZetaBound.lean) applies the
rational result. [TwoPrimeDirichletGram.lean](../Analysis/TwoPrimeDirichletGram.lean)
applies the field theorem to all levels and checks the transitive axioms of
the joint RH, GRH and trace inequality theorem.
