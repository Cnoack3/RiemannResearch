/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Rigid
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Endpoint

set_option autoImplicit false

/-!
# Rigidity of endpoint tests
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Momentum

theorem Momentum.stable_clockHoriz : Stable ClockHoriz :=
  (stableObs_s.ge _).and (stableObs_s.le _)

theorem ClockSector.stable_core (I : ClockSector) : Stable I.core :=
  ((stableObs_coord _).gt _).and ((stableObs_coord _).lt _)

theorem ClockSector.stable_endpoint (I : ClockSector) : Stable I.Endpoint :=
  stable_clockHoriz.and I.stable_core

end OAI.NumberTheory.ExtendedRiemannHypothesis
