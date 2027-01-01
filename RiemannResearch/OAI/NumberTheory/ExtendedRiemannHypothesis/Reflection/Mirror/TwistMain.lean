/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistSpec
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacitySpec
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyLaw
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistWire

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

theorem statement [PriceCorrespondence] (copy : CopyLaw) (cap : Capacity.ControlledVectors) :
    Statement := by
  intro K _ _ S hS p hp
  have : Nonempty ↥S := ⟨⟨0, hS.origin⟩⟩
  refine ⟨twistPrice p, ⟨twistPrice_laws p copy, ?_⟩, ?_⟩
  · exact wire_price copy cap hS p hp
  · intro A _ _ a b hb D _ _
    exact mirror_limit p copy a b hb D

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
