/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract

import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Finish
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTheorem
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Result

set_option autoImplicit false

/-!
# Full digits

Putting together all the pieces of the clock upgrade: given the split theorem, the pulse theorem
and read results, get full digits at all indices.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Primes

/-- Full digit theorem (given splitting, pulse and read results). -/
theorem digit [FiniteRead] (split : Fan.SplittingThm) (pulse : Resonance.PulseTheorem)
    {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (hq : 1000000 ≤ Q.q)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨lo, seeds⟩ := pulse Q hq sa H J
  exact Upgrade.digit bits_thm (jobThm split) hq lo seeds

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
