/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Law
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Law

import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Paired
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Proof
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Envelope

set_option autoImplicit false

/-!
# The phase and envelope laws

Unconditional proofs. The laws are classes so that applications can take
them as parameters instead of importing all the proofs at once.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- Phase reduction along tag certificates. -/
public theorem phaseLaw : PhaseLaw :=
  @phaseLaw_of_paired Mask.law (@pairedLaw Mask.law)

/-- Asymptotic thermal-cold comparison via tag covers. -/
public theorem envelope : EnvelopeLaw :=
  @envelopeLaw Mask.law phaseLaw

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
