import RiemannResearch.Analysis.RunRectangle
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.HeatPrimeInversion
import RiemannResearch.Analysis.RunRightTail
import RiemannResearch.Analysis.ActualZetaGoodLandauHorizontals
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.FullLine
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary estimates for the Gaussian zeta contour

Source: HeatPrimeTest.md §3 and the user-provided argument. Work with the
upward left vertical and the kernel incorporating the minus sign of the
logarithmic derivative. Good heights use the checked Landau strip estimate
(local zero counts and the functional equation). The two vertical integrals
are absolutely convergent. The bound after normalization on the left is
uniform for every slope j > 0 and every real center h ≥ j.
-/

noncomputable section
open Filter MeasureTheory Complex Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

/-- The left line, oriented upwards. -/
def heatLeftPoint (t : ℝ) : ℂ := ((-(1 / 2) : ℝ) : ℂ) + t * I

@[simp] theorem heatLeftPoint_re (t : ℝ) : (heatLeftPoint t).re = -(1 / 2) := by
  simp [heatLeftPoint]

@[simp] theorem heatLeftPoint_im (t : ℝ) : (heatLeftPoint t).im = t := by
  simp [heatLeftPoint]

private theorem left_continuous :
    Continuous (fun t : ℝ => logDeriv riemannZeta (heatLeftPoint t)) := by
  have hp : Continuous heatLeftPoint := by unfold heatLeftPoint; fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hn : riemannZeta (heatLeftPoint t) ≠ 0 := by
    intro h
    have hh := (strip_zero_of_ge_neg_half (heatLeftPoint_re t).ge h).2.1
    norm_num at hh
  have ha := riemannZeta_analyticOnNhd_compl_one (heatLeftPoint t) (by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro he
    have := congrArg Complex.re he
    norm_num at this)
  have hc : ContinuousAt (fun z => logDeriv riemannZeta z) (heatLeftPoint t) :=
    ha.deriv.continuousAt.div ha.continuousAt hn
  exact hc.comp hp.continuousAt

/-- Logarithmic growth on the left, with the compact segment included. -/
theorem heatLeft_logDeriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
      ‖logDeriv riemannZeta (heatLeftPoint t)‖ ≤ B * (1 + Real.log (2 + |t|)) := by
  obtain ⟨K, hK, hG⟩ := WeilEF.norm_logDeriv_GammaR_high_strip
  obtain ⟨M, hM, hR⟩ := WeilEF.norm_logDeriv_zeta_le_of_one_lt_re (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (-7 : ℝ)) (b := 7) |>.image left_continuous.norm).bddAbove
  refine ⟨|A| + M + 2 * K, by positivity, fun t => ?_⟩
  have hlog : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  rcases le_total |t| 7 with ht | ht
  · have hb : ‖logDeriv riemannZeta (heatLeftPoint t)‖ ≤ A := hA ⟨t, abs_le.mp ht, rfl⟩
    exact hb.trans ((le_abs_self _).trans ((by linarith : |A| ≤ |A| + M + 2 * K).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))))
  have hi : (heatLeftPoint t).im ≠ 0 := by
    rw [heatLeftPoint_im]
    exact abs_pos.mp (by linarith)
  have hr : 1 - heatLeftPoint t = ((3 / 2 : ℝ) : ℂ) + (-t : ℝ) * I := by
    apply Complex.ext <;> simp
    ring
  have hn : riemannZeta (1 - heatLeftPoint t) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have h₁ := hG (heatLeftPoint t) (by norm_num) (by norm_num) (by simpa using ht)
  have h₂ := hG (1 - heatLeftPoint t) (by norm_num) (by norm_num) (by simpa using ht)
  simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, heatLeftPoint_im] at h₁ h₂
  have h₃ : ‖logDeriv riemannZeta (1 - heatLeftPoint t)‖ ≤ M := by rw [hr]; exact hR (-t)
  rw [logDeriv_riemannZeta_functional hi hn, XiPrime.Hardy.logDeriv_chiFE hi]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) h₃).trans ?_
  rw [norm_neg]
  linarith only [h₁, h₂, abs_nonneg A, hK, hM,
    mul_nonneg (abs_nonneg A) hlog, mul_nonneg hM hlog]

/-- One fixed integrable majorant, before inserting the center or the slope. -/
def heatLeftWeight (t : ℝ) : ℝ :=
  Real.exp (-(1 / 4) * t ^ 2) * ‖logDeriv riemannZeta (heatLeftPoint t)‖

theorem heatLeftWeight_integrable : Integrable heatLeftWeight := by
  obtain ⟨B, hB, h⟩ := heatLeft_logDeriv_bound
  have hc : Continuous heatLeftWeight :=
    (show Continuous (fun t : ℝ => Real.exp (-(1 / 4) * t ^ 2)) by fun_prop).mul
      left_continuous.norm
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul
    (B * 8)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ heatLeftWeight t by
    unfold heatLeftWeight; positivity)]
  have hl : 1 + Real.log (2 + |t|) ≤ 8 * Real.exp (t ^ 2 / 8) := by
    have h₁ := Real.log_le_sub_one_of_pos (show 0 < 2 + |t| by positivity)
    have h₂ := sq_nonneg (|t| - 1 / 2)
    rw [sub_sq, sq_abs] at h₂
    linarith only [h₁, h₂, Real.add_one_le_exp (t ^ 2 / 8)]
  refine (mul_le_mul_of_nonneg_left ((h t).trans (mul_le_mul_of_nonneg_left hl hB))
    (Real.exp_pos (-(1 / 4) * t ^ 2)).le).trans ?_
  rw [show -(1 / 8 : ℝ) * t ^ 2 = -(1 / 4) * t ^ 2 + t ^ 2 / 8 by ring, Real.exp_add]
  exact le_of_eq (by ring)

/-- The integral includes the same negative logarithmic derivative as runRight. -/
def runLeft (j : ℕ) (h : ℝ) : ℝ :=
  (∫ t : ℝ, runKernel j h (heatLeftPoint t)).re / (2 * Real.pi)

theorem runKernel_left_bound {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) (t : ℝ) :
    ‖runKernel j h (heatLeftPoint t)‖ ≤ (Real.exp (-h) * runScale j h) * heatLeftWeight t := by
  rw [runKernel_norm, heatLeftPoint_re, heatLeftPoint_im, norm_neg, heatLeftWeight,
    ← mul_assoc, runScale, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg t)]

theorem runKernel_left_integrable {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    Integrable (fun t : ℝ => runKernel j h (heatLeftPoint t)) := by
  have hc : Continuous (fun t : ℝ => runKernel j h (heatLeftPoint t)) := by
    refine Continuous.mul ?_ left_continuous.neg
    unfold heatTransform heatLeftPoint
    fun_prop
  exact (heatLeftWeight_integrable.const_mul _).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (runKernel_left_bound hj hh))

def heatLeftCost : ℝ := (∫ t : ℝ, heatLeftWeight t) / (2 * Real.pi)

theorem heatLeftCost_nonneg : 0 ≤ heatLeftCost := by
  exact div_nonneg (integral_nonneg (fun t => by unfold heatLeftWeight; positivity))
    (by positivity)

theorem runLeft_bound {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    |runLeft j h / runScale j h| ≤ heatLeftCost * Real.exp (-h) := by
  have hs := runScale_pos j h
  have hp : 0 < 2 * Real.pi := by positivity
  have hb := (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
    (integral_mono (runKernel_left_integrable hj hh).norm
      (heatLeftWeight_integrable.const_mul _) (runKernel_left_bound hj hh)))
  rw [integral_const_mul] at hb
  rw [runLeft, abs_div, abs_div, abs_of_pos hp, abs_of_pos hs, heatLeftCost]
  rw [div_le_iff₀ hs, div_le_iff₀ hp]
  refine hb.trans (le_of_eq ?_)
  field_simp

/-- The horizontal segment is always oriented from left to right. -/
def runHorizontal (j : ℕ) (h y : ℝ) : ℂ :=
  ∫ x in (-(1 / 2) : ℝ)..2, runKernel j h ((x : ℂ) + y * I)

private theorem horizontal_exponent {j : ℕ} (hj : 0 < j) {h x y R : ℝ}
    (hh : (j : ℝ) ≤ h) (hx : -(1 / 2) ≤ x) (hx' : x ≤ 2)
    (hy : y = R ∨ y = -R) (hR : 4 * h + 8 ≤ R) :
    h * (x + (x ^ 2 - y ^ 2) / (4 * (j : ℝ))) ≤ -R := by
  have hp : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hp' : 0 < (j : ℝ) := by positivity
  have hy' : y ^ 2 = R ^ 2 := by rcases hy with rfl | rfl <;> ring
  have hx2 : x ^ 2 ≤ 4 := by nlinarith
  have hq : x ^ 2 - y ^ 2 ≤ 0 := by rw [hy']; nlinarith
  have hd : h * ((x ^ 2 - y ^ 2) / (4 * (j : ℝ))) ≤ (x ^ 2 - y ^ 2) / 4 := by
    field_simp
    linarith only [mul_le_mul_of_nonpos_right hh hq]
  rw [mul_add]
  rw [hy'] at hd ⊢
  nlinarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ h by linarith),
    mul_le_mul_of_nonneg_right (show 8 ≤ R by linarith) (show 0 ≤ R by linarith)]

/-- A common sequence works for both reflected sides, for each j, h.
The final vertical estimate does not depend on this choice of heights. -/
theorem runHorizontal_vanish {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      (∀ i, 0 < R i ∧ ∀ z, IsNontrivialZero z → z.im ≠ R i) ∧
      Tendsto (fun i => runHorizontal j h (R i)) atTop (𝓝 0) ∧
      Tendsto (fun i => runHorizontal j h (-R i)) atTop (𝓝 0) := by
  obtain ⟨C, hC, R, hr⟩ := WeilEF.good_heights_full_landau_strip
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (show ∀ i : ℕ, (i : ℝ) ≤ R i from fun i => by linarith [(hr i).1])
      tendsto_natCast_atTop_atTop
  have he : Tendsto (fun i => (R i) ^ 2 * Real.exp (-(R i))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hR
  have hsmall : Tendsto (fun i => (10 * C) * ((R i) ^ 2 * Real.exp (-(R i)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (10 * C)
  have hv (y : ℕ → ℝ) (hy : ∀ i, y i = R i ∨ y i = -R i) :
      Tendsto (fun i => runHorizontal j h (y i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [hR.eventually_ge_atTop (4 * h + 8)] with i hi
    have hri := (hr i).1
    have hl : (Real.log ((i : ℝ) + 10)) ^ 2 ≤ (2 * R i) ^ 2 := by
      apply pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]))
      linarith [Real.log_le_sub_one_of_pos (show 0 < (i : ℝ) + 10 by positivity),
        Nat.cast_nonneg (α := ℝ) i]
    have hb (x : ℝ) (hx : x ∈ Set.uIoc (-(1 / 2) : ℝ) 2) :
        ‖runKernel j h ((x : ℂ) + (y i) * I)‖ ≤ Real.exp (-R i) * (C * (2 * R i) ^ 2) := by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hx₁ := hx.1.le
      have hx₂ := hx.2
      have hd := ((hr i).2.2 ((x : ℂ) + (y i) * I) (by simpa using hy i)
        (by simp; linarith) (by simpa using hx₂)).2
      rw [runKernel_norm, norm_neg]
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hd.trans (mul_le_mul_of_nonneg_left hl hC.le))
        (norm_nonneg _) (Real.exp_pos _).le
      simpa using horizontal_exponent hj hh hx₁ hx₂ (hy i) hi
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ => runKernel j h ((x : ℂ) + (y i) * I)) hb).trans ?_
    norm_num
    exact le_of_eq (by ring)
  refine ⟨R, hR, ?_, hv R (fun _ => Or.inl rfl), hv (fun i => -R i) (fun _ => Or.inr rfl)⟩
  intro i
  refine ⟨by linarith [(hr i).1, Nat.cast_nonneg (α := ℝ) i], fun z hz heq => ?_⟩
  exact ((hr i).2.2 z (Or.inl heq) (by linarith [hz.2.1]) (by linarith [hz.2.2])).1 hz.1

#print axioms runLeft_bound
#print axioms runHorizontal_vanish

end RiemannResearch.Analysis.PrimeRuns
