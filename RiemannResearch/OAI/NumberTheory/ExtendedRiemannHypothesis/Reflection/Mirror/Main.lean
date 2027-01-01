/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Spec
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Bound
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistMain
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityMain
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitUnfoldProof
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddProof
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.MeanWidth
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Existence

set_option autoImplicit false

/-!
# The mirror bound

Unconditional synthesis.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice

theorem mirrorBound : MirrorBound := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.spectralPrice
  have := widLaw_of_rates SpectralPrice.triangle SpectralPrice.flat
  exact @mirrorBound_of _ _ unfold_pages
    (Twist.statement SpectralPrice.copy (Capacity.controlledVectors add_point))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
