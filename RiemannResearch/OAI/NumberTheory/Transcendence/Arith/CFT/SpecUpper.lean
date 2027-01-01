/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.CFT.Field
public import RiemannResearch.OAI.NumberTheory.Transcendence.Arith.Adele.Norm

set_option autoImplicit false

-- Use the same transparency for rational casts as Mathlib 4.34.
attribute [local implicit_reducible] Rat.castHom

/-!
# Auxiliary assembly nodes
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

/-- Upper bound on norm index, via estimates of L-series among other things. -/
def UpperNorm : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L], IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K)) →
      (Idele.diag.range ⊔ (Idele.normMap (algebraMap K L)).range).index ≤ Module.finrank K L

/-- The norm-subgroup case of existence for cyclic extensions. -/
def WeakExistence : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (χ : GalChar K) (ψ : Hecke K),
    (Idele.normMap (algebraMap K χ.H)).range ≤ ψ.ker → ∃ χ' : GalChar K, Match χ' ψ

end OAI.NumberTheory.Transcendence.Arith.CFT
