# External family proofs · 18 December 2026

Module `RiemannResearch.Analysis.ExternalFamilyGrowth` in the ArithmeticKPZ namespace.

## Proved locally

- `strip_avoids_integers` excludes the image of any subset of the integers from the open strip. This covers all three branches of the external trivial-zero definition.
- `lines_of_external` maps the two theorem signatures to `PrimitiveLines ∧ FieldLines`. ERH is specialized to universe zero and the continuation is kept explicit.
- `growth_of_lines` yields `FamilyGrowth`, the joint mass band and zero speeds for every sequence of trace rows and every time-dependent mask. Absolute summability is part of the row data. Shape and measurability are still needed.

## Open integration

The following is the pending downstream module, **not checked in this build**. It needs the [solution file](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean), not the challenge statements.

```lean
import RiemannResearch.Analysis.ExternalFamilyGrowth
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

namespace RiemannResearch.Analysis.ArithmeticKPZ

theorem family_growth.{u} : FamilyGrowth.{u} :=
  growth_of_lines (lines_of_external
    (@OAI.NumberTheory.GRH.trivialZeros)
    OAI.NumberTheory.GRH.generalized_riemann_hypothesis
    OAI.NumberTheory.ERH.extended_riemann_hypothesis)

#print axioms family_growth
end RiemannResearch.Analysis.ArithmeticKPZ
```

The [external audit](https://math.mit.edu/~drew/erh/index.html) used Lean 4.34.1 and Mathlib d13f23b7. The local toolchain is 4.33.0-rc2. The pinned Lake package fails its checkout validation for iut when nested under this project. Bazel also needs an OAI repository and import mapping. The external solution and its imports must be built with the same Lean and Mathlib as the deductions. Check the closed theorem type and its axiom report before promoting this result.
