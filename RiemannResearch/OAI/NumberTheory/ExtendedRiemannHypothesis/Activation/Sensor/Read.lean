/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Defs
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Read

set_option autoImplicit false

/-! # The read of a sensor -/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.read {R L : Type} [CommRing R]
    {S : Sensors R L} {z : L → R} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    (S.bose V).Read (Signal.C z) t.mask.profile := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact V.read_maskBose S.masks S.z i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
