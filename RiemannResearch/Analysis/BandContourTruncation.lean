/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandContour

/-! # Unrounded Euler truncation in the projected signed contour

The finite Euler reading is paired directly with the projected phase. On
the signed rectangle this truncates one side only. The amplitude error is
bounded by (2+(T−1)|u|)/(πX) uniformly in real u, so the bound applies to
every fixed interval of unfolded frequencies by setting u = α log T.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy PrimeCountingWindow PositiveGapFourierTruncation
  MontgomeryPositiveGap ZeroOrdinate IntegratedCountingPairing ActualZeroAbelPairing

private theorem wave_norm (u t : ℝ) : ‖ZeroOrdinate.phase u t‖ = 1 := by
  simp [ZeroOrdinate.phase, Complex.norm_exp]

private theorem deriv_norm (u t : ℝ) : ‖ordinateWaveDerivative u t‖ = |u| := by
  simp [ordinateWaveDerivative, Real.norm_eq_abs]

/-- Error of an Abel reading from a prefix bounded on the entire interval. -/
theorem ordinateAbelAmplitude_le {T : ℝ} (hT : 1 ≤ T) (u : ℝ) {P : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t, |P t| ≤ C) :
    ‖ordinateAbelAmplitude P T u‖ ≤ (2 + (T-1)*|u|)*C := by
  have hp (t : ℝ) : ‖(P t:ℂ) * ZeroOrdinate.phase u t‖ ≤ C := by
    rw [norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hC t
  have hd (t : ℝ) : ‖(P t:ℂ) * ordinateWaveDerivative u t‖ ≤ C*|u| := by
    rw [norm_mul, deriv_norm, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC t) (abs_nonneg _)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := T)
    (f := fun t : ℝ => (P t:ℂ)*ordinateWaveDerivative u t) (C := C*|u|) (fun t _ => hd t)
  rw [abs_of_nonneg (sub_nonneg.mpr hT)] at hi
  unfold ordinateAbelAmplitude abelPairing
  calc
    _ ≤ (C+C) + C*|u| * (T-1) :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hp T) (hp 1))) hi)
    _ = _ := by ring

theorem ordinateAbelAmplitude_truncated_sub {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    ordinateAbelAmplitude (truncatedPrefix X 1) T u - ordinateSum T u =
      ordinateAbelAmplitude (fun t => (prefixCorrection X 1 t).re) T u := by
  let P := fun t => (prefixCorrection X 1 t).re
  have hp : Continuous P := Complex.continuous_re.comp (prefixCorrection_continuous hX 1)
  have hi : IntervalIntegrable (fun t => (P t:ℂ) * ordinateWaveDerivative u t) volume 1 T :=
    ((Complex.continuous_ofReal.comp hp).mul
      (continuous_ordinateWaveDerivative u)).intervalIntegrable _ _
  have he : ordinateAbelAmplitude (truncatedPrefix X 1) T u =
      ordinateAbelAmplitude (fun t => primePrefix 1 t + P t) T u := by
    apply ordinateAbelAmplitude_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    dsimp only [P]
    rw [bandContour_prefix_eq_count, truncatedPrefix_eq hX zero_lt_one bandContour_base ht.1]
  rw [he, ordinateAbelAmplitude_add (primePrefix_wave_intervalIntegrable hT u) hi,
    ordinateAbelAmplitude_primePrefix hT, add_sub_cancel_left]

theorem ordinateAbelAmplitude_truncation_error {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    ‖ordinateAbelAmplitude (truncatedPrefix X 1) T u - ordinateSum T u‖ ≤
      (2+(T-1)*|u|)/(Real.pi*(X:ℝ)) := by
  rw [ordinateAbelAmplitude_truncated_sub hX hT, ← mul_one_div]
  exact ordinateAbelAmplitude_le hT u fun t =>
    (Complex.abs_re_le_norm _).trans (norm_prefixCorrection_le hX 1 t)

theorem bandContour_truncation_error {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT : 1 ≤ T) {B α : ℝ}
    (hα : |α| ≤ B) :
    ‖ordinateAbelAmplitude (truncatedPrefix X 1) T (α*Real.log T) - ordinateSum T (α*Real.log T)‖ ≤
      (2+(T-1)*(B*Real.log T))/(Real.pi*(X:ℝ)) := by
  refine (ordinateAbelAmplitude_truncation_error hX hT _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.log_nonneg hT)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hα (Real.log_nonneg hT)) (sub_nonneg.mpr hT))

end RiemannResearch.Analysis.MontgomeryPrimeTrace
