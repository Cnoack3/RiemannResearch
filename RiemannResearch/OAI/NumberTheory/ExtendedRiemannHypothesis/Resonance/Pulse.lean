/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Proof
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem

set_option autoImplicit false

/-!
# Pulse theorem

Put the ingredients together. The integer circuit construction, the
propagation/tangent/secant price lower bound, and their integration
give low digits and high seeds. We include one more geometric split
on the seeds to facilitate upgrading them to full digits downstream.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Reflection.Mirror

/-- Pulse theorem (low digits and high seeds). -/
theorem pulse : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct Fan.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer Probes.rulebook
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed Fan.splitting⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
