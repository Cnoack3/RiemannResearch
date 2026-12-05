import RiemannResearch.Analysis.IntegratedThetaHolderWeight
import RiemannResearch.Analysis.IntegratedThetaGaussianPassage

/-!
# A square-root modulus of continuity for the actual unsmoothed zero trace

The constant is one fixed convergent series over actual zeros. The growth
rate can be any upper bound for their real displacements.
-/

noncomputable section
namespace RiemannResearch.Analysis.IntegratedThetaHeatTrace

private theorem exp_sub_one_sqrt (z : ℂ) (hre : z.re ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ (Real.exp 1 + 2) * Real.sqrt ‖z‖ := by
  rcases le_or_gt ‖z‖ 1 with hsmall | hbig
  · have hroot : Real.sqrt ‖z‖ ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hsmall
    have hnorm : ‖z‖ ≤ Real.sqrt ‖z‖ := by
      nlinarith [Real.sq_sqrt (norm_nonneg z),
        mul_nonneg (Real.sqrt_nonneg ‖z‖) (sub_nonneg.mpr hroot)]
    exact (Complex.norm_exp_sub_one_le hsmall).trans
      (mul_le_mul (by linarith [Real.exp_pos (1:ℝ)]) hnorm (norm_nonneg _) (by positivity))
  · have hroot : 1 ≤ Real.sqrt ‖z‖ := by simpa using Real.sqrt_le_sqrt hbig.le
    have h := norm_sub_le (Complex.exp z) 1
    rw [Complex.norm_exp, norm_one] at h
    have hA : Real.exp z.re ≤ Real.exp 1 := Real.exp_le_exp.mpr hre
    have hB : Real.exp 1 + 2 ≤ (Real.exp 1 + 2) * Real.sqrt ‖z‖ := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hroot (show 0 ≤ Real.exp 1 + 2 by positivity)
    exact h.trans (le_trans (by linarith) hB)

theorem center_norm_le (ρ : ActualZero) : ‖center ρ‖ ≤ 1 + |(ρ:ℂ).im| := by
  have h := Complex.norm_le_abs_re_add_abs_im (center ρ)
  have him : (center ρ).im = (ρ:ℂ).im := by simp [center]
  rw [center_re, him] at h
  linarith [displacement_abs_le ρ]

theorem coefficient_center_half_bound (ρ : ActualZero) :
    ‖coefficient ρ‖ * Real.sqrt ‖center ρ‖ ≤ 4 * holderWeight ρ := by
  have h1 := coefficient_norm_le ρ
  have h2 := coeffRe_le_ordinate ρ
  change coeffRe ρ ≤ 2 * (mult ρ / (1+(ρ:ℂ).im^2)) at h2
  have h3 : ‖coefficient ρ‖ ≤ 4 * (mult ρ / (1+(ρ:ℂ).im^2)) := by linarith
  calc
    _ ≤ (4 * (mult ρ / (1+(ρ:ℂ).im^2))) * Real.sqrt (1+|(ρ:ℂ).im|) :=
      mul_le_mul h3 (Real.sqrt_le_sqrt (center_norm_le ρ)) (Real.sqrt_nonneg _)
        (by have h := mult_pos ρ; positivity)
    _ = _ := by unfold holderWeight; ring

/-- Unconditional single-mode Hölder estimate with multiplicity. -/
theorem term_half_holder {D u h : ℝ} (hu : 0 ≤ u) (hh : |h| ≤ 1) (ρ : ActualZero)
    (hd : displacement ρ ≤ D) :
    |term 0 (u+h) ρ - term 0 u ρ| ≤ holderWeight ρ *
      ((4 * (Real.exp 1 + 2)) * Real.exp (D*u) * Real.sqrt |h|) := by
  have hfac : mode ρ (u+h) - mode ρ u =
      mode ρ u * (Complex.exp (center ρ * (h:ℂ)) - 1) := by
    simp only [mode, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  have hre (r : ℝ) : (center ρ * (r:ℂ)).re = displacement ρ * r := by
    simp [Complex.mul_re, center_re]
  have hdisp := le_abs_self (displacement ρ * h)
  rw [abs_mul] at hdisp
  have hh' : (center ρ * (h:ℂ)).re ≤ 1 := by
    rw [hre]
    have h := mul_le_mul (displacement_abs_le ρ) hh (abs_nonneg _) (by norm_num)
    linarith
  have hdexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hu)
  have hfactor := exp_sub_one_sqrt (center ρ * (h:ℂ)) hh'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.sqrt_mul (norm_nonneg _)] at hfactor
  rw [← mode_re, ← mode_re, ← Complex.sub_re]
  calc
    |(mode ρ (u+h) - mode ρ u).re| ≤ ‖mode ρ (u+h) - mode ρ u‖ := Complex.abs_re_le_norm _
    _ = (‖coefficient ρ‖ * Real.exp (displacement ρ * u)) *
        ‖Complex.exp (center ρ * (h:ℂ)) - 1‖ := by
      rw [hfac, norm_mul, mode, norm_mul, Complex.norm_exp, hre]
    _ ≤ (‖coefficient ρ‖ * Real.exp (D*u)) *
        ((Real.exp 1+2) * (Real.sqrt ‖center ρ‖ * Real.sqrt |h|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdexp (norm_nonneg _)) hfactor (norm_nonneg _)
        (by positivity)
    _ = (‖coefficient ρ‖ * Real.sqrt ‖center ρ‖) *
        ((Real.exp 1+2) * Real.exp (D*u) * Real.sqrt |h|) := by ring
    _ ≤ (4*holderWeight ρ) * ((Real.exp 1+2) * Real.exp (D*u) * Real.sqrt |h|) :=
      mul_le_mul_of_nonneg_right (coefficient_center_half_bound ρ) (by positivity)
    _ = _ := by ring

def holderConstant : ℝ := (∑' ρ : ActualZero, holderWeight ρ) * (4*(Real.exp 1+2))

theorem holderConstant_nonneg : 0 ≤ holderConstant :=
  mul_nonneg (tsum_nonneg holderWeight_nonneg) (by positivity)

/-- The actual zero trace has the half-Hölder bound on the nonnegative
logarithmic half-line used by ordinary-prime windows. -/
theorem trace_half_holder {D : ℝ} (hd : ∀ ρ : ActualZero, displacement ρ ≤ D)
    {u h : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u+h) (hh : |h| ≤ 1) :
    |trace 0 (u+h) - trace 0 u| ≤ holderConstant * Real.exp (D*u) * Real.sqrt |h| := by
  unfold trace
  rw [← (summable_term 0 (u+h) le_rfl hu').tsum_sub (summable_term 0 u le_rfl hu)]
  unfold holderConstant
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ (∑' ρ : ActualZero, holderWeight ρ) *
        ((4*(Real.exp 1+2)) * Real.exp (D*u) * Real.sqrt |h|) := by
      apply tsum_of_norm_bounded (holderWeight_summable.hasSum.mul_right _)
      intro ρ
      simpa only [Real.norm_eq_abs] using term_half_holder hu hh ρ (hd ρ)
    _ = _ := by ring

end RiemannResearch.Analysis.IntegratedThetaHeatTrace
