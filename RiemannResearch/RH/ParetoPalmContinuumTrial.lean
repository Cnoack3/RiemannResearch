import RiemannResearch.RH.ParetoPalmTranslateMoments
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # First-order continuum trial at a simple critical zero

In a complex Banach space, integrate a smooth curve against the modulated
physical fractional-part kernel after shrinking its argument. At a simple
critical zero the constant term is zero and the rescaled integral tends
in norm to a nonzero scalar times the derivative of the curve at zero.
This isolates the continuum calculation from the divisor discretization.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace RiemannResearch.RH.Pareto.PalmTranslate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

private def anchor (γ : ℝ) : ℂ := (1/2:ℂ) + γ * Complex.I

/-- H can be a scalar test profile or a curve in a Banach space of functions. -/
def continuumTrial (γ : ℝ) (H : ℝ → E) (h : ℝ) : E :=
  ∫ y : ℝ, momentIntegrand 0 (anchor γ) y • H (h * (-y))

theorem continuumTrial_zero (γ : ℝ) (H : ℝ → E) :
    continuumTrial γ H 0 = angularMoment 0 γ • H 0 := by
  simp only [continuumTrial, zero_mul, integral_smul_const, angularMoment_eq, moment, anchor]

/-- The first macroscopic derivative is the true first signed Fourier moment. -/
theorem continuumTrial_hasDerivAt (γ : ℝ) (H H' : ℝ → E)
    (hD : ∀ u, HasDerivAt H (H' u) u) (C : ℝ) (hC : ∀ u, ‖H' u‖ ≤ C) :
    HasDerivAt (continuumTrial γ H) (angularMoment 1 γ • H' 0) 0 := by
  let s := anchor γ
  have hs : (1/4:ℝ) < s.re ∧ s.re < 3/4 := by simp [s, anchor]; norm_num
  let F (h y : ℝ) := momentIntegrand 0 s y • H (h * (-y))
  let G (h y : ℝ) := momentIntegrand 1 s y • H' (h * (-y))
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun u => (hD u).continuousAt
  have hw := moment_integrable 0 hs
  have hv := moment_integrable 1 hs
  have hF (h : ℝ) : AEStronglyMeasurable (F h) volume :=
    hw.1.smul ((hH.comp (continuous_const.mul continuous_id.neg)).aestronglyMeasurable)
  have hF0 : Integrable (F 0) := by
    simpa [F] using hw.smul_const (H 0)
  have hG0 : AEStronglyMeasurable (G 0) volume := by
    simpa [G] using (hv.smul_const (H' 0)).1
  have hb : ∀ᵐ y ∂volume, ∀ h ∈ (univ : Set ℝ), ‖G h y‖ ≤ ‖momentIntegrand 1 s y‖ * C := by
    exact ae_of_all _ fun y h _ => by
      change ‖momentIntegrand 1 s y • H' (h * (-y))‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hd : ∀ᵐ y ∂volume, ∀ h ∈ (univ : Set ℝ), HasDerivAt (F · y) (G h y) h := by
    apply ae_of_all
    intro y h _
    have hline := (hasDerivAt_id' h).mul_const (-y)
    have hp := ((hD (h * (-y))).scomp h hline).const_smul (momentIntegrand 0 s y)
    have hscalar (v : E) :
        momentIntegrand 0 s y • ((-y) • v) = momentIntegrand 1 s y • v := by
      rw [← smul_one_smul ℂ (-y) v, ← mul_smul, Complex.real_smul, mul_one]
      congr 1
      simp only [momentIntegrand, pow_zero, one_mul, pow_one, Complex.ofReal_neg]
      ring
    simpa only [F, G, id_eq, one_mul, Pi.smul_def, Function.comp_def, hscalar] using hp
  have hi := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (x₀ := (0 : ℝ)) univ_mem (.of_forall hF) hF0 hG0 hb (hv.norm.mul_const C) hd).2
  have he : (∫ y, G 0 y) = angularMoment 1 γ • H' 0 := by
    simp only [G, zero_mul, integral_smul_const, s, anchor, angularMoment_eq, moment]
  rw [he] at hi
  exact hi

/-- At a simple critical zero the normalized continuum trial has a nonzero coefficient. -/
theorem continuumTrial_simple_limit (γ : ℝ)
    (hm : analyticOrderAt riemannZeta ((1/2 : ℂ) + γ * Complex.I) = 1)
    (H H' : ℝ → E) (hD : ∀ u, HasDerivAt H (H' u) u)
    (C : ℝ) (hC : ∀ u, ‖H' u‖ ≤ C) :
    angularMoment 1 γ ≠ 0 ∧
      Tendsto (fun h : ℝ => h⁻¹ • continuumTrial γ H h) (𝓝[≠] 0)
        (𝓝 (angularMoment 1 γ • H' 0)) := by
  obtain ⟨hz, hn⟩ := first_nonzero_angularMoment γ 1 (by simpa using hm)
  refine ⟨hn, ?_⟩
  have h := (continuumTrial_hasDerivAt γ H H' hD C hC).tendsto_slope_zero
  simpa only [zero_add, continuumTrial_zero, hz 0 Nat.zero_lt_one, zero_smul, sub_zero] using h

end RiemannResearch.RH.Pareto.PalmTranslate
