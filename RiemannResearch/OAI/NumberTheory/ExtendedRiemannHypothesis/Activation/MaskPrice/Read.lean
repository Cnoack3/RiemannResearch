/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Defs
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Embedding
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read

set_option autoImplicit false

/-! # Reading genuine signals from a family of masks -/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {R L α : Type} [CommRing R] [Finite α]
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)

lemma applied_maskBose (i : α) :
    (M i).Applied (V.maskBose M x) (fun y => Sum.inr ⟨i, y⟩) (Signal.C (x i)) := by
  simpa only [Signal.rename_C] using
    (Bose.empty R V).applied_masks M (fun j => Signal.C (x j)) i

lemma read_maskBose (i : α) :
    (V.maskBose M x).Read (Signal.C (x i)) (M i).profile :=
  (V.applied_maskBose M x i).read

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
