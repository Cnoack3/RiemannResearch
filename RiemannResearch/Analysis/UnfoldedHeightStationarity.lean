import RiemannResearch.Analysis.ActualUnfoldedOccurrenceMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Translations of the actual zero-occurrence law

Shifting the uniform physical sampling height changes only the two
boundary strips. Retaining their signs gives the bound with the oscillation
of the test. No zero-spacing or multiplicity estimate enters.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology Interval
namespace RiemannResearch.Analysis.AriasRodgersHeight
open MontgomeryPositiveGap

theorem height_shift_boundary {T : ℝ} (hT : 0 < T) (d : ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) :
    (∫ t, f (t+d) ∂heightMeasure T) - ∫ t, f t ∂heightMeasure T =
      ((∫ t in 2*T..2*T+d, f t) - ∫ t in T..T+d, f t) / T := by
  rw [expected_eq_intervalMean hT, expected_eq_intervalMean hT,
    intervalIntegral.integral_comp_add_right, ← sub_div,
    intervalIntegral.integral_interval_sub_interval_comm
      (hf (T+d) (2*T+d)) (hf T (2*T)) (hf (T+d) T),
    intervalIntegral.integral_symm (a := T+d) (b := T),
    intervalIntegral.integral_symm (a := 2*T+d) (b := 2*T)]
  ring

private theorem bounded_intervalIntegrable {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) (a b : ℝ) : IntervalIntegrable f volume a b := by
  constructor <;> apply (integrableOn_const (measure_Ioc_lt_top.ne)).mono' hf.aestronglyMeasurable
  all_goals exact ae_of_all _ hb

theorem height_shift_bound {T : ℝ} (hT : 0 < T) (d : ℝ) {f : ℝ → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ t, ‖f t‖ ≤ M) :
    |(∫ t, f (t+d) ∂heightMeasure T) - ∫ t, f t ∂heightMeasure T| ≤ 2*M*|d|/T := by
  rw [height_shift_boundary hT d (bounded_intervalIntegrable hf hb), abs_div, abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  have hI (a : ℝ) : |∫ t in a..a+d, f t| ≤ M * |d| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := a+d) (f := f) (C := M) (fun x _ => hb x)
  exact (abs_sub _ _).trans (by linarith [hI (2*T), hI T])

/-- Changing the physical height is the same translation for every occurrence rank. -/
theorem unfoldedConfiguration_shift {T : ℝ} (hL : unfoldingScale T ≠ 0) (t d : ℝ) :
    (unfoldedConfiguration T t).map (fun x => x-d) =
      unfoldedConfiguration T (t+d/unfoldingScale T) := by
  classical
  ext B hB
  have hm : Measurable (fun x : ℝ => x-d) := measurable_id.sub_const d
  rw [Measure.map_apply hm hB]
  simp only [unfoldedConfiguration, Measure.sum_apply _ hB, Measure.sum_apply _ (hm hB)]
  apply tsum_congr
  intro j
  rw [Measure.dirac_apply' _ (hm hB), Measure.dirac_apply' _ hB]
  have he : unfoldingScale T*(signedOrdinate j-t)-d =
      unfoldingScale T*(signedOrdinate j-(t+d/unfoldingScale T)) := by field_simp [hL] <;> ring
  change (if unfoldingScale T*(signedOrdinate j-t)-d ∈ B then (1:ENNReal) else 0) =
    (if unfoldingScale T*(signedOrdinate j-(t+d/unfoldingScale T)) ∈ B then 1 else 0)
  simp only [he]

theorem unfolded_shift_bound {T : ℝ} (hT : 1 < T) (d : ℝ) {F : Measure ℝ → ℝ}
    (hF : Measurable F) {M : ℝ} (hbound : ∀ m, ‖F m‖ ≤ M) :
    |(∫ t, F ((unfoldedConfiguration T t).map (fun x => x-d)) ∂heightMeasure T) -
      ∫ t, F (unfoldedConfiguration T t) ∂heightMeasure T| ≤
      2*M*|d| / unfoldingScale T / T := by
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  simp_rw [unfoldedConfiguration_shift hs.ne']
  simpa only [Function.comp_apply, abs_div, abs_of_pos hs, mul_div_assoc] using
    height_shift_bound (zero_lt_one.trans hT) (d/unfoldingScale T)
      (hF.comp (measurable_unfoldedConfiguration T)) (fun t => hbound _)

/-- The finite-height boundary estimate goes to zero for every fixed shift
and bounded measurable observable of the actual measure-valued configuration. -/
theorem unfolded_shift_tendsto (d : ℝ) {F : Measure ℝ → ℝ}
    (hF : Measurable F) {M : ℝ} (hbound : ∀ m, ‖F m‖ ≤ M) :
    Tendsto (fun T => (∫ t, F ((unfoldedConfiguration T t).map (fun x => x-d)) ∂heightMeasure T) -
      ∫ t, F (unfoldedConfiguration T t) ∂heightMeasure T) atTop (𝓝 0) := by
  have hscale : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hlim : Tendsto (fun T : ℝ => 2*M*|d| / unfoldingScale T / T) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv, mul_zero] using
      ((tendsto_const_nhds (x := 2*M*|d|)).mul (tendsto_inv_atTop_zero.comp hscale)).mul tendsto_inv_atTop_zero
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (1:ℝ), hlim.eventually_lt_const hε] with T hT he
  rw [Real.dist_eq, sub_zero]
  exact (unfolded_shift_bound hT d hF hbound).trans_lt he

end RiemannResearch.Analysis.AriasRodgersHeight
