/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.UnboundedGain
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FreeCost
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Digit
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Pulse
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem

set_option autoImplicit false

/-!
# Geometric side of the finite comparison

Here we integrate the digit theorem (pulse construction plus high-digit
upgrade) and the assembly theorem.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Primes

attribute [local instance] readKnowledge

/-- Digit theorem for the comparison with arbitrary cold plane prices. -/
theorem hasDigitCircuits {K : Type} [Field K] [NumberField K]
    (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J :=
  Clock.digit Fan.splitting Resonance.pulse Q hq sa H J

/-- Geometric construction: any desired lower bound on gain can be
achieved by admissible examples at sufficiently large regular scales.
See `GainLowerBound` for the quantifiers. -/
theorem gainLowerBound : GainLowerBound := by
  intro K _ _ Q hq sa H J
  exact DigitSum.unboundedGain_of_digitCircuits (hasDigitCircuits Q hq sa H J)

end OAI.NumberTheory.ExtendedRiemannHypothesis
