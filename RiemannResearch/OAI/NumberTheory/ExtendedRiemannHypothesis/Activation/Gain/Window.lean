/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Tent

set_option autoImplicit false

/-!
# Window containing the peak region of a sensor
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

/-- Conditions ensuring the tent has strictly negative profile outside a window
and is strictly below a peak bound. Require room at the left endpoint to use
it as a cutoff (`Tent.ValidCut`) for this and neighboring tents. -/
structure Tent.Window (t : Tent) (d u peak : ℝ) : Prop where
  pos : 0 < d
  lt : d < u
  f_neg : t.f d < 0
  f_lt : t.f d < t.g d
  g_neg : t.g u < 0
  bound (s : ℝ) : t.W s < peak

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
