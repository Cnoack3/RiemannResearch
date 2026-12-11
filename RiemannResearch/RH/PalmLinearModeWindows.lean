import RiemannResearch.RH.PalmLinearMode
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The first nonconstant polynomial mode has positive trace on every bounded
window of positive Lebesgue measure, including windows with empty interior. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.SparseComposite

private def linearNumerator (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x) - (Real.pi * x) * Real.cos (Real.pi * x)

private theorem linearIntegral_scaled (x : ℝ) :
    (2 * Real.pi * x) ^ 2 *
        (∫ t in Icc (0 : ℝ) (1 / 2), t * Real.sin (2 * Real.pi * x * t)) =
      linearNumerator x := by
  let a := 2 * Real.pi * x
  let F := fun t : ℝ => Real.sin (a * t) - (a * t) * Real.cos (a * t)
  have hd (t : ℝ) : HasDerivAt F (a ^ 2 * (t * Real.sin (a * t))) t := by
    have ht : HasDerivAt (fun y : ℝ => a * y) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    convert ht.sin.sub (ht.mul ht.cos) using 1 <;> first | rfl | ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => a ^ 2 * (t * Real.sin (a * t))) by
      fun_prop).intervalIntegrable 0 (1 / 2))
  rw [intervalIntegral.integral_of_le (by norm_num), integral_const_mul,
    ← integral_Icc_eq_integral_Ioc] at h
  have ha : a * (1 / 2) = Real.pi * x := by dsimp [a]; ring
  dsimp only [F] at h
  rw [ha] at h
  simpa [linearNumerator, a] using h

/-- The Fourier coefficient can vanish only on a Lebesgue-null set. -/
theorem linearModeMass_ae_pos : ∀ᵐ x : ℝ, 0 < linearModeMass x := by
  have han : AnalyticOnNhd ℝ linearNumerator univ := by
    intro x _
    unfold linearNumerator
    fun_prop
  have hn : ¬ EqOn linearNumerator 0 univ := by
    intro h
    have h1 := h (mem_univ (1 : ℝ))
    simp [linearNumerator, Real.pi_ne_zero] at h1
  have hne := (han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left hn
  have hvol : ∀ᵐ x : ℝ, linearNumerator x ≠ 0 := by
    change {x : ℝ | linearNumerator x ≠ 0} ∈ ae (volume : Measure ℝ)
    simpa only [Measure.restrict_univ] using
      (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ hne)
  filter_upwards [hvol] with x hx
  have hi : (∫ t in Icc (0 : ℝ) (1 / 2), t * Real.sin (2 * Real.pi * x * t)) ≠ 0 := by
    intro h
    exact hx ((linearIntegral_scaled x).symm.trans (by rw [h, mul_zero]))
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero hi)

theorem linearModeTrace_pos_of_bounded {W : Set ℝ} {R : ℝ}
    (hsub : W ⊆ Icc (-R) R) (hvol : 0 < volume W) :
    0 < ∫ x in W, linearModeMass x := by
  have hi : IntegrableOn linearModeMass W :=
    continuous_linearModeMass.continuousOn.integrableOn_Icc.mono_set hsub
  have hn : 0 ≤ᵐ[volume.restrict W] linearModeMass := by
    apply Eventually.of_forall
    intro x
    change 0 ≤ linearModeMass x
    unfold linearModeMass
    positivity
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
  have heq : (Function.support linearModeMass ∩ W : Set ℝ) =ᵐ[volume] W := by
    filter_upwards [linearModeMass_ae_pos] with x hx
    exact propext (and_iff_right hx.ne')
  rwa [measure_congr heq]

end RiemannResearch.RH.Pareto.SparseComposite
