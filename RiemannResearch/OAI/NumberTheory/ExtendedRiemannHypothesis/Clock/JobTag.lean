/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Endpoint
public import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CoreTest

set_option autoImplicit false

/-!
# Postcondition of a job: tag

In an algebraic tag test the job computes, in the output sector of the packet, the product bit *
anchor, scaled by `γ ^ d` (`d` is the number of scaled slots). This is contingent on a
single one of the low signals passing tag one in the window band. In directions outside the
sector it is zero. All these assertions are modulo passing tag `m`; and we only care about
momenta with horizontal coordinate near one.
-/

@[expose] public section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}

/-- Tag postcondition for an output signal `r`. -/
def Tag (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (k : Type) [Field k] (A : SpectralAlgebra k p.m) (t : CoreTest K A E),
    t.Available T → t.red γ ≠ 0 →
    ∀ i : Fin p.B,
      (∀ P : Momentum, ↑(p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * p.b : ℝ) →
        A.Pass 1 (t.eval (j.low i)) P) →
      (∀ P, j.Iw.Endpoint P →
        A.Pass p.m (t.eval (fun e => γ ^ p.d * (j.bit e * j.y e) - r e)) P) ∧
      (∀ P : Momentum, P.ClockHoriz → ¬ j.Iw.Endpoint P →
        A.Pass p.m (t.eval r) P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
