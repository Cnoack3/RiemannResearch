/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs

set_option autoImplicit false

/-! Angular integral in the mirror bound. -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

def coneIntegral : ℝ :=
  ∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
