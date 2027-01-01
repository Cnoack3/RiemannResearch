/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.API
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Cost
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.ComparisonMain

set_option autoImplicit false

/-! # Radial probe rules -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

/-- Radial probes for finite tensors, given the upstream finite-read and
mask laws. See `Reflection.Probes.API` for the statement. -/
public theorem rulebook [FiniteRead] [Mask.Law] : Rulebook := by
  intro q hq J E hE hne T
  obtain ⟨D, hD⟩ := exists_tariff J T
  exact D.extend hD

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
