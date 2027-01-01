/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Compose
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Binary

set_option autoImplicit false

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

/-- Integer splitting theorem. -/
public theorem splitting : SplittingThm := by
  intro K _ _
  obtain ⟨C, h⟩ := binary K
  exact ⟨max 10000 C, fun Q hQ =>
    splitting_of_binary (max_le_iff.mp hQ).1 (h Q (max_le_iff.mp hQ).2)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
