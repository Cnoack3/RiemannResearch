/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Proof
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law

import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Proof

set_option autoImplicit false

/-!
# The mask law
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

/-- Lower and upper pressure bounds for masks. -/
public theorem law : Law := @law_of_bose Bose.law

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
