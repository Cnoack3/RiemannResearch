import RiemannResearch.Analysis.ActualZeroGaussianLaplace
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.TwoPrimeMellinSpectrum
import RiemannResearch.Analysis.TwoPrimeTrace
import RiemannResearch.Analysis.TwoPrimeTraceGram
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Mellin continuation of the two-prime zeta trace

After the substitution x = exp t the one-sided Mellin integral is a Laplace
integral. We identify it with the reciprocal-weighted Cauchy sum to the
right of 1, then continue equality of germs under a bound on the trace.
Both signs of the ordinates and every analytic multiplicity are retained.

TwoPrimeMellinSpectrum supplies the shared analytic argument. Here we
instantiate it with the actual zeta zeros and their exact reciprocal sum,
including the damping variant used by TwoPrimeZetaOneSided.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.TwoPrimeTraceGram
open ActualZeroHorizontalEnergy ActualZeroReciprocalConstant

/-- The coefficient of the actual zero, counted with its analytic multiplicity. -/
def residueWeight (r : ActualZero) : ℂ :=
  (zeroMult (r : ℂ) : ℂ) / ((r : ℂ) * (1 - (r : ℂ)))

/-- Meromorphic representative. Values at poles play no role in the germ statements. -/
def zetaResolvent (s : ℂ) : ℂ :=
  ∑' r : ActualZero, residueWeight r / (s - (r : ℂ))

private def zetaSpectrum : MellinSpectrum where
  toZeroConfig := zetaZeros zetaSeam
  interior := fun r => r.property.2
  summable := paired_reciprocal_summable

theorem zetaResolvent_meromorphic (p : ℂ) : MeromorphicAt zetaResolvent p :=
  zetaSpectrum.resolvent_meromorphic p

theorem zetaResolvent_residue (r : ActualZero) :
    Tendsto (fun w => (w - (r : ℂ)) * zetaResolvent w) (𝓝[≠] (r : ℂ))
      (𝓝 (residueWeight r)) :=
  zetaSpectrum.resolvent_residue r

/-- One-sided Mellin integral in logarithmic coordinates. -/
def zetaMellin (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, Complex.exp ((1 / 2 - s) * (t : ℂ)) * zetaWave t

theorem zetaMellin_initial {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp ((1 / 2 - s) * (t : ℂ)) * zetaWave t) (Ioi 0) ∧
    zetaMellin s = zetaResolvent s :=
  zetaSpectrum.mellin_initial hs

theorem zetaMellin_analytic_of_damping
    (hdamp : ∀ b : ℝ, 0 < b → b ≤ 1 →
      IntegrableOn (fun t : ℝ => Real.exp (-b * t) * ‖zetaWave t‖) (Ioi 0)) :
    AnalyticOnNhd ℂ zetaMellin {s : ℂ | 1 / 2 < s.re} :=
  zetaSpectrum.mellin_analytic_of_damping hdamp

theorem zetaMellin_analytic {B : ℝ} (hb : ∀ t : ℝ, 0 < t → ‖zetaWave t‖ ≤ B) :
    AnalyticOnNhd ℂ zetaMellin {s : ℂ | 1 / 2 < s.re} :=
  zetaSpectrum.mellin_analytic hb

theorem zetaResolvent_continuation_of_analytic (ha : AnalyticOnNhd ℂ zetaMellin {s : ℂ | 1 / 2 < s.re})
    (p : ℂ) (hp : 1 / 2 < p.re) : zetaMellin =ᶠ[𝓝[≠] p] zetaResolvent :=
  zetaSpectrum.resolvent_continuation_of_analytic ha p hp

theorem zetaResolvent_continuation {B : ℝ} (hb : ∀ t : ℝ, 0 < t → ‖zetaWave t‖ ≤ B)
    (p : ℂ) (hp : 1 / 2 < p.re) : zetaMellin =ᶠ[𝓝[≠] p] zetaResolvent :=
  zetaSpectrum.resolvent_continuation hb p hp

/-- The exact local extension hypothesis for the two-prime criterion. -/
theorem zetaResolvent_extension (hb : ∀ t, ‖zetaWave t‖ ≤ reciprocalConstant)
    (p : ℂ) (hp : 1 / 2 < p.re) :
    ∃ F : ℂ → ℂ, ContinuousAt F p ∧ F =ᶠ[𝓝[≠] p] zetaResolvent :=
  ⟨zetaMellin, (zetaMellin_analytic (fun t _ => hb t) p hp).continuousAt,
    zetaResolvent_continuation (fun t _ => hb t) p hp⟩

/-- An equivalence. The two-prime bound remains a substantive arithmetic assertion. -/
theorem rh_iff_zeta_word_bound :
    RiemannHypothesis ↔ ∀ w, ‖zetaWave (word w)‖ ≤ reciprocalConstant :=
  rh_iff_zeta_word_bound_of_mellin zetaResolvent (fun r _ => zetaResolvent_residue r)
    zetaResolvent_extension

theorem rh_iff_zeta_bound :
    RiemannHypothesis ↔ ∀ t, ‖zetaWave t‖ ≤ reciprocalConstant :=
  rh_iff_zeta_word_bound.trans (zeta_word_bound_iff reciprocalConstant)

run_cmd do
  for decl in [``zetaResolvent_meromorphic, ``zetaResolvent_residue, ``zetaMellin_initial,
      ``zetaMellin_analytic_of_damping, ``zetaMellin_analytic,
      ``zetaResolvent_continuation_of_analytic, ``zetaResolvent_continuation, ``zetaResolvent_extension,
      ``rh_iff_zeta_word_bound, ``rh_iff_zeta_bound] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
