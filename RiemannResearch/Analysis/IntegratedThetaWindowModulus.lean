import RiemannResearch.Analysis.IntegratedThetaActualDisplacement

/-! # Quantitative removal of the logarithm in a short real-prime interval -/

noncomputable section
namespace RiemannResearch.Analysis.IntegratedThetaHeatTrace
open PrimePhasePassage.SharedArray

theorem log_window_displacement {x y : ℝ} (hx : 4 ≤ x) (hpow : 4 ≤ x^(1/10:ℝ))
    (hl : x-x^(9/10:ℝ) ≤ y) (hr : y ≤ x) :
    2 ≤ y ∧ |Real.log y-Real.log x| ≤ 2*x^(-(1/10:ℝ)) ∧ |Real.log y-Real.log x| ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < x^(1/10:ℝ) := Real.rpow_pos_of_pos hx0 _
  have hpow' : x^(9/10:ℝ) = x/x^(1/10:ℝ) := by
    rw [show (9/10:ℝ) = 1-1/10 by norm_num, Real.rpow_sub hx0, Real.rpow_one]
  have hm : x^(9/10:ℝ) ≤ x/2 := by
    rw [hpow', div_le_div_iff₀ hp (by norm_num)]
    nlinarith [mul_nonneg hx0.le (show 0 ≤ x^(1/10:ℝ)-2 by linarith)]
  have hy2 : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hd : |Real.log y-Real.log x| = Real.log (x/y) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hy0 hr)), Real.log_div hx0.ne' hy0.ne']
    ring
  have hm2 : x/y-1 ≤ 2/x^(1/10:ℝ) := by
    rw [div_sub_one hy0.ne', div_le_div_iff₀ hy0 hp]
    have hv := sub_le_iff_le_add.mpr (by linarith : x ≤ x^(9/10:ℝ) + y)
    have hv' := mul_le_mul_of_nonneg_right hv hp.le
    rw [hpow', div_mul_cancel₀ _ hp.ne'] at hv'
    linarith
  have hout : |Real.log y-Real.log x| ≤ 2/x^(1/10:ℝ) := by
    rw [hd]
    exact (Real.log_le_sub_one_of_pos (div_pos hx0 hy0)).trans hm2
  have h2 : 2/x^(1/10:ℝ) ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  exact ⟨hy2, by simpa [Real.rpow_neg hx0.le, div_eq_mul_inv] using hout, hout.trans h2⟩

/-- The analytic loss on [x−x^0.9,x] is at most 2H Q^(d−1/25) whenever
Q^0.9≤x≤Q. The spare 1/200 in the exponent makes the comparison uniform. -/
theorem trace_loss_on_window {Q x y : ℝ} (hQ : 1 < Q) (hx : 4 ≤ x)
    (hpow : 4 ≤ x^(1/10:ℝ)) (hlo : Q^(9/10:ℝ) ≤ x) (hhi : x ≤ Q)
    (hl : x-x^(9/10:ℝ) ≤ y) (hr : y ≤ x) :
    2 ≤ y ∧ |trace 0 (Real.log y) - trace 0 (Real.log x)| ≤
      2*holderConstant * Q^(maximalDisplacement-1/25:ℝ) := by
  obtain ⟨hy, hlog, hunit⟩ := log_window_displacement hx hpow hl hr
  have hx0 : 0 < x := by linarith
  have hQ0 := zero_lt_one.trans hQ
  have hdiff := trace_half_holder actual_displacement_le
    (u := Real.log x) (h := Real.log y-Real.log x) (Real.log_nonneg (by linarith))
    (by linarith [Real.log_nonneg (show 1 ≤ y by linarith)]) hunit
  rw [show Real.log x + (Real.log y - Real.log x) = Real.log y by ring] at hdiff
  have hsqrt : Real.sqrt |Real.log y-Real.log x| ≤ 2*x^(-(1/20:ℝ)) := by
    have h := Real.sqrt_le_sqrt hlog
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x^(-(1/10:ℝ))),
      ← Real.rpow_mul hx0.le,
      show (-(1/10:ℝ))*(1/2) = -(1/20:ℝ) by norm_num] at h
    have h2 : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    exact h.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _))
  have hxloss : x^(-(1/20:ℝ)) ≤ Q^(-(9/200:ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hQ0 _) hlo
      (by norm_num : -(1/20:ℝ) ≤ 0)
    rw [← Real.rpow_mul hQ0.le, show (9/10:ℝ) * (-(1/20)) = -(9/200:ℝ) by norm_num] at h
    exact h
  have hexp : Real.exp (maximalDisplacement*Real.log x) ≤ Q^maximalDisplacement := by
    rw [mul_comm, ← Real.rpow_def_of_pos hx0]
    exact Real.rpow_le_rpow hx0.le hhi maximalDisplacement_nonneg
  refine ⟨hy, hdiff.trans ?_⟩
  calc
    holderConstant * Real.exp (maximalDisplacement * Real.log x) *
        Real.sqrt |Real.log y - Real.log x| ≤
        (holderConstant * Q^maximalDisplacement) * (2*Q^(-(9/200:ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp holderConstant_nonneg)
        (hsqrt.trans (mul_le_mul_of_nonneg_left hxloss (by norm_num))) (Real.sqrt_nonneg _)
        (mul_nonneg holderConstant_nonneg (Real.rpow_nonneg hQ0.le _))
    _ = (2*holderConstant)*Q^(maximalDisplacement + (-(9/200:ℝ))) := by
      rw [Real.rpow_add hQ0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ.le (by linarith)) (by nlinarith [holderConstant_nonneg])

end RiemannResearch.Analysis.IntegratedThetaHeatTrace
