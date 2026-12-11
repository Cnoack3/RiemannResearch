import RiemannResearch.RH.ParetoPalmTranslateMoments
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Translation errors for the fractional-part kernel

The positive increment of the kernel is bounded using monotonicity of
the integer part. The signed increment has integral zero. Thus bounding
its positive part suffices for both the L¹ and L² moduli required to
discretize smooth Mellin translates.
-/

noncomputable section
open Set Filter MeasureTheory

namespace RiemannResearch.RH.Pareto.PalmTranslate
open RiemannResearch.RH.PrimeTreeMellinLaws

theorem kernel_nonneg (y : ℝ) : 0 ≤ kernel y :=
  mul_nonneg (Real.exp_pos _).le (Int.fract_nonneg _)

theorem kernel_le_one (y : ℝ) : kernel y ≤ 1 := by
  apply (le_abs_self _).trans ((kernel_le_exp y).trans _)
  apply Real.exp_le_one_iff.mpr
  linarith [abs_nonneg y]

theorem kernel_integrable : Integrable kernel := by
  have he : kernel = logWeight (1/2) := by
    funext y
    rw [kernel, logWeight, show -(1/2:ℝ)*y = -y/2 by ring, mul_comm]
  rw [he]
  exact integrable_logWeight _ (by norm_num) (by norm_num)

/-- The one-sided estimate does not count or locate the jumps of the kernel. -/
theorem kernel_positive_increment (y : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    kernel y - kernel (y-h) ≤ h * Real.exp (y/2) := by
  have h₁ : Real.exp (y-h) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
  have hf : (⌊Real.exp (y-h)⌋ : ℝ) ≤ (⌊Real.exp y⌋ : ℝ) := by
    exact_mod_cast Int.floor_mono h₁
  have hfract : Int.fract (Real.exp y) - Int.fract (Real.exp (y-h)) ≤
      Real.exp y - Real.exp (y-h) := by
    unfold Int.fract
    linarith
  have hfac : Real.exp (-y/2) ≤ Real.exp (-(y-h)/2) :=
    Real.exp_le_exp.mpr (by linarith)
  have he : Real.exp (y-h) = Real.exp y * Real.exp (-h) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hprod : Real.exp (-y/2) * Real.exp y = Real.exp (y/2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp (-y/2) * (Int.fract (Real.exp y) - Int.fract (Real.exp (y-h))) := by
      unfold kernel
      rw [mul_sub]
      linarith [mul_le_mul_of_nonneg_right hfac (Int.fract_nonneg (Real.exp (y-h)))]
    _ ≤ Real.exp (-y/2) * (Real.exp y - Real.exp (y-h)) :=
      mul_le_mul_of_nonneg_left hfract (Real.exp_pos _).le
    _ = (1 - Real.exp (-h)) * Real.exp (y/2) := by rw [he, ← hprod]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-h)]) (Real.exp_pos _).le

private theorem abs_add_self_le {x b : ℝ} (hb : 0 ≤ b) (h : x ≤ b) : |x|+x ≤ 2*b := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; linarith
  · rw [abs_of_neg (lt_of_not_ge hx)]; linarith

private theorem translate_L1_pos {h : ℝ} (hh : 0 < h) :
    (∫ y : ℝ, |kernel y - kernel (y-h)|) ≤ 8 * Real.sqrt h := by
  let Δ (y : ℝ) := kernel y - kernel (y-h)
  let g (y : ℝ) := |Δ y| + Δ y
  let Y := -Real.log h
  have hi : Integrable Δ := kernel_integrable.sub (kernel_integrable.comp_sub_right h)
  have habs : Integrable (fun y => |Δ y|) := by simpa only [Real.norm_eq_abs] using hi.norm
  have hg : Integrable g := habs.add hi
  have hzer : (∫ y, Δ y) = 0 := by
    rw [show Δ = fun y => kernel y - kernel (y-h) from rfl,
      integral_sub kernel_integrable (kernel_integrable.comp_sub_right h),
      integral_sub_right_eq_self, sub_self]
  have htotal : (∫ y, |Δ y|) = ∫ y, g y := by
    dsimp only [g]
    rw [integral_add habs hi, hzer, add_zero]
  have hl : (∫ y in Iic Y, g y) ≤ 2*h * (Real.exp ((1/2)*Y) / (1/2)) := by
    rw [← integral_exp_mul_Iic (by norm_num : (0:ℝ) < 1/2) Y, ← integral_const_mul]
    apply setIntegral_mono_on hg.integrableOn
      ((integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/2) Y).const_mul (2*h)) measurableSet_Iic
    intro y _
    have hy := abs_add_self_le (mul_nonneg hh.le (Real.exp_pos _).le)
      (kernel_positive_increment y hh.le)
    change |Δ y| + Δ y ≤ _
    convert hy using 1
    rw [show y/2 = 1/2*y by ring]
    ring
  have hr : (∫ y in Ioi Y, g y) ≤ 2 * (-Real.exp ((-1/2)*Y) / (-1/2)) := by
    rw [← integral_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0) Y, ← integral_const_mul]
    apply setIntegral_mono_on hg.integrableOn
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0) Y).const_mul 2) measurableSet_Ioi
    intro y _
    apply abs_add_self_le (Real.exp_pos _).le
    calc
      Δ y ≤ kernel y := sub_le_self _ (kernel_nonneg _)
      _ ≤ Real.exp ((-1/2)*y) := by
        rw [kernel, show (-1/2:ℝ)*y = -y/2 by ring]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Int.fract_lt_one _).le
  have hS : Real.exp (Real.log h/2) = Real.sqrt h := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hh]
    congr 1
    ring
  change (∫ y, |Δ y|) ≤ _
  rw [htotal, ← intervalIntegral.integral_Iic_add_Ioi (b := Y) hg.integrableOn hg.integrableOn]
  apply (add_le_add hl hr).trans (le_of_eq _)
  rw [show (1/2:ℝ)*Y = -(Real.log h/2) by dsimp [Y]; ring, Real.exp_neg, hS,
    show (-1/2:ℝ)*Y = Real.log h/2 by dsimp [Y]; ring, hS]
  field_simp [(Real.sqrt_pos.2 hh).ne'] <;> nlinarith [Real.sq_sqrt hh.le]

/-- The full-line L¹ error is at most eight times the square root of the log-distance. -/
theorem translate_L1 (h : ℝ) :
    (∫ y : ℝ, |kernel y - kernel (y-h)|) ≤ 8 * Real.sqrt |h| := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · have he := integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => |kernel y - kernel (y-(-h))|) h
    have hx : (∫ y : ℝ, |kernel y - kernel (y-h)|) =
        ∫ y : ℝ, |kernel (y-h) - kernel ((y-h)-(-h))| := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change |kernel y - kernel (y-h)| = |kernel (y-h) - kernel ((y-h)-(-h))|
        rw [sub_neg_eq_add, sub_add_cancel, abs_sub_comm]
    rw [hx, he, abs_of_neg hh]
    exact translate_L1_pos (neg_pos.mpr hh)
  · simp
  · rw [abs_of_pos hh]; exact translate_L1_pos hh

/-- Since the kernel takes values in [0,1], the square of the L² translation
error is bounded by the same L¹ modulus. -/
theorem translate_L2_sq (h : ℝ) :
    (∫ y : ℝ, (kernel y - kernel (y-h))^2) ≤ 8 * Real.sqrt |h| := by
  let Δ (y : ℝ) := kernel y - kernel (y-h)
  have h1 (y : ℝ) : |Δ y| ≤ 1 := by
    apply abs_le.mpr
    dsimp [Δ]
    constructor <;> linarith [kernel_nonneg y, kernel_nonneg (y-h), kernel_le_one y, kernel_le_one (y-h)]
  have hsq (y : ℝ) : (Δ y)^2 ≤ |Δ y| := by
    rw [← sq_abs, pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) (h1 y)
  have hi : Integrable Δ := kernel_integrable.sub (kernel_integrable.comp_sub_right h)
  have habs : Integrable (fun y => |Δ y|) := by simpa only [Real.norm_eq_abs] using hi.norm
  have hisq : Integrable (fun y => (Δ y)^2) := by
    apply habs.mono' (hi.1.pow 2)
    exact ae_of_all _ fun y => by
      change ‖(Δ y)^2‖ ≤ |Δ y|
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq y
  exact (integral_mono hisq habs hsq).trans (translate_L1 h)

end RiemannResearch.RH.Pareto.PalmTranslate
