/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight

set_option autoImplicit false

/-!
# Height input (unconditional)

Apply the height obstruction to obtain a cold price satisfying the height inequality.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence.Schanuel

public theorem exists_price : HeightInput := by
  intro K _ h
  obtain ⟨H, ho, ht⟩ := exists_of_heightObstruction heightObstruction K h
  exact ⟨H, archOnly_height ho, ht⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
