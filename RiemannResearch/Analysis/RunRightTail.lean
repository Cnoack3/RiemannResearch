import RiemannResearch.Analysis.RunPrimeReading
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncating the right vertical integral at fixed slope

Outside the fixed height T > 2j the real exponent of the heat transform
at abscissa 2 is at most −h. Comparing the integrand to its value at h = 1
bounds the entire discarded integral by a constant times exp(1 − h).
There is no contour shift in this argument.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology ArithmeticFunction

namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

def runKernel (j : ℕ) (h : ℝ) (s : ℂ) : ℂ :=
  heatTransform h (h / j) s * (-logDeriv riemannZeta s)

theorem runKernel_norm (j : ℕ) (h : ℝ) (s : ℂ) :
    ‖runKernel j h s‖ =
      Real.exp (h * (s.re + (s.re^2 - s.im^2) / (4 * (j : ℝ)))) *
        ‖-logDeriv riemannZeta s‖ := by
  rw [runKernel,norm_mul,heatTransform,Complex.norm_exp]
  congr 2
  simp only [Complex.add_re,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,sq,zero_mul,sub_zero]
  rw [← div_div]
  ring

theorem runRight_integral (j : ℕ) (h : ℝ) :
    runRight h (h / j) =
      (∫ t : ℝ, runKernel j h (2 + (t : ℂ) * Complex.I)).re / (2 * Real.pi) := by
  unfold runRight runKernel
  rw [show ((2 : ℝ) : ℂ) = 2 by norm_num]

/-- The positive p = 2 summand and the already established inversion
rule out the zero value assigned to a nonintegrable Bochner integral. -/
theorem runKernel_right_integrable {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : 0 < h) :
    Integrable (fun t : ℝ => runKernel j h (2 + (t : ℂ) * Complex.I)) := by
  have ha : 0 < h / (j : ℝ) := by positivity
  have hw : 0 < (Λ 2 : ℝ) * heatWeight h (h / j) (Real.log 2) := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,heatWeight]
    exact mul_pos (Real.log_pos (by norm_num)) (div_pos (Real.exp_pos _)
      (Real.sqrt_pos.mpr (by positivity)))
  have hp : 0 < heatMangoldt h (h / j) :=
    hw.trans_le ((summable_heatMangoldt h ha).le_tsum 2 fun _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (heatWeight_nonneg _ _ _))
  by_contra hi
  have he := runRight_eq h ha
  rw [runRight_integral,integral_undef hi,Complex.zero_re,zero_div] at he
  exact hp.ne he

private theorem right_exponent {j : ℕ} (hj : 4 ≤ j) {T : ℝ} (hT : 2 * (j : ℝ) < T)
    {t : ℝ} (ht : t ∉ Set.Ioc (-T) T) :
    2 + ((2:ℝ)^2 - t^2) / (4 * (j : ℝ)) ≤ -1 := by
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hjp : (0 : ℝ) < j := by linarith
  have hsq : (2 * (j : ℝ))^2 ≤ t^2 := by
    by_cases h : -T < t
    · have h' : T < t := lt_of_not_ge fun h' => ht ⟨h,h'⟩
      exact pow_le_pow_left₀ (by positivity) (hT.le.trans h'.le) _
    · have h' : 2 * (j : ℝ) ≤ -t := by linarith
      simpa only [neg_sq] using pow_le_pow_left₀ (by positivity) h' 2
  have hu : ((2:ℝ)^2 - t^2) / (4 * (j : ℝ)) ≤ -3 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (j : ℝ))).mpr
    nlinarith only [hsq,hj',sq_nonneg ((j : ℝ) - 4)]
  linarith only [hu]

theorem runKernel_right_tail_le {j : ℕ} (hj : 4 ≤ j) {T : ℝ} (hT : 2 * (j : ℝ) < T)
    {h : ℝ} (hh : 1 ≤ h) {t : ℝ} (ht : t ∉ Set.Ioc (-T) T) :
    ‖runKernel j h (2 + (t : ℂ) * Complex.I)‖ ≤
      Real.exp (1 - h) * ‖runKernel j 1 (2 + (t : ℂ) * Complex.I)‖ := by
  have hr : (2 + (t : ℂ) * Complex.I).re = 2 := by simp
  have hi : (2 + (t : ℂ) * Complex.I).im = t := by simp
  rw [runKernel_norm,runKernel_norm,hr,hi,← mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (right_exponent hj hT ht) (sub_nonneg.mpr hh)]

private theorem integral_tail_bound {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hb : ∀ t : ℝ, t ∉ Set.Ioc (-T) T → ‖f t‖ ≤ B * ‖g t‖) :
    ‖(∫ t : ℝ, f t) - (∫ t in -T..T, f t)‖ ≤ B * ∫ t : ℝ, ‖g t‖ := by
  have hs : MeasurableSet (Set.Ioc (-T) T) := measurableSet_Ioc
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),← integral_indicator hs,
    ← integral_sub hf (hf.indicator hs), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (hf.sub (hf.indicator hs)).norm (hg.norm.const_mul B)
  intro t
  change ‖f t - (Set.Ioc (-T) T).indicator f t‖ ≤ B * ‖g t‖
  by_cases ht : t ∈ Set.Ioc (-T) T
  · rw [Set.indicator_of_mem ht,sub_self,norm_zero]
    exact mul_nonneg hB (norm_nonneg _)
  · rw [Set.indicator_of_notMem ht,sub_zero]
    exact hb t ht

/-- An unnormalized tail bound with a fixed integrable majorant. -/
theorem runRightTail_bound {j : ℕ} (hj : 4 ≤ j) {T : ℝ} (hT : 2 * (j : ℝ) < T)
    {h : ℝ} (hh : 1 ≤ h) :
    |runRight h (h / j) -
      (∫ t in -T..T, runKernel j h (2 + (t : ℂ) * Complex.I)).re / (2 * Real.pi)| ≤
      Real.exp (1 - h) *
        ((∫ t : ℝ, ‖runKernel j 1 (2 + (t : ℂ) * Complex.I)‖) / (2 * Real.pi)) := by
  have hjp : 0 < j := by omega
  have hT' : 0 ≤ T := (show 0 ≤ 2 * (j : ℝ) by positivity).trans hT.le
  have hπ : 0 < 2 * Real.pi := by positivity
  have hd := integral_tail_bound (runKernel_right_integrable hjp (zero_lt_one.trans_le hh))
    (runKernel_right_integrable hjp zero_lt_one) hT' (Real.exp_pos (1 - h)).le
    (fun _ ht => runKernel_right_tail_le hj hT hh ht)
  rw [runRight_integral,← sub_div,← Complex.sub_re,abs_div,abs_of_pos hπ,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hd) hπ.le

theorem runRightTail {j : ℕ} (hj : 4 ≤ j) {T : ℝ} (hT : 2 * (j : ℝ) < T) :
    Tendsto (fun h : ℝ => (runRight h (h / j) -
      (∫ t in -T..T, runKernel j h (2 + (t : ℂ) * Complex.I)).re / (2 * Real.pi)) /
        runScale j h) atTop (𝓝 0) := by
  let A := (∫ t : ℝ, ‖runKernel j 1 (2 + (t : ℂ) * Complex.I)‖) / (2 * Real.pi)
  have he : Tendsto (fun h : ℝ => Real.exp (1 - h)) atTop (𝓝 0) := by
    simpa only [sub_eq_add_neg,Real.exp_add,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp 1))
  have hlim := he.mul_const A
  rw [zero_mul] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
  have hh' := zero_lt_one.trans_le hh
  have hs : 1 ≤ runScale j h := by
    rw [runScale,Real.one_le_exp_iff]
    positivity
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (runScale_pos j h)]
  exact (div_le_self (abs_nonneg _) hs).trans (runRightTail_bound hj hT hh)

#print axioms runKernel_right_integrable
#print axioms runRightTail_bound
#print axioms runRightTail

end RiemannResearch.Analysis.PrimeRuns
