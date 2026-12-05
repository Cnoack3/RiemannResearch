/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomeryPrimeProbeSharpWidths

/-! # The signed first correction to the logarithmic prime-probe energy

The positive-gap comparison samples the signed argument increment at actual
zero occurrences. Here we evaluate the deterministic prime term to first order,
with a remainder bounded by a constant times the width over the square of the
logarithm. This uses the centered Abel formula in MontgomeryPrimeProbeMertensTests
and the exact mixed sine-integral term in MontgomeryPrimeProbeSharpWidths.
The actual sampled discrepancy remains in the signed comparison.
-/

noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter MeasureTheory Set MontgomeryPositiveGap
open scoped Topology

private def probeTestSlope (B L y : ℝ) : ℝ :=
  B * Real.sinc (B * y) - B * Real.sinc (B * (L - y))

private theorem probeTest_hasDerivAt (B L y : ℝ) :
    HasDerivAt (probeMixedKernel B L) (probeTestSlope B L y) y := by
  have hsi (x : ℝ) : HasDerivAt probeSi (Real.sinc x) x :=
    intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable 0 x)
      Real.continuous_sinc.stronglyMeasurable.stronglyMeasurableAtFilter
      Real.continuous_sinc.continuousAt
  have h := ((hsi _).comp y ((hasDerivAt_id y).const_mul B)).add
    ((hsi _).comp y (((hasDerivAt_id y).const_sub L).const_mul B))
  unfold probeTestSlope
  rw [show B * Real.sinc (B * y) - B * Real.sinc (B * (L - y)) =
    Real.sinc (B * y) * (B * 1) + Real.sinc (B * (L - y)) * (B * (-1)) by ring]
  exact h

/-- Both endpoint weights are equal. The first is the signed Mertens constant,
and the other contains the vanishing remainder at the cutoff. -/
theorem probeMixedKernel_test_center_eq {B L : ℝ} (hL : 0 ≤ L) :
    primeLogTest L (probeMixedKernel B L) =
      (mertensCenter + logMertensRemainder L) * probeSi (B * L) -
        ∫ y in (0 : ℝ)..L, logMertensRemainder y *
          (B * Real.sinc (B * y) - B * Real.sinc (B * (L - y))) := by
  have hz : probeSi 0 = 0 := by simp [probeSi]
  rw [primeLogTest_abel hL (probeTest_hasDerivAt B L) (by unfold probeTestSlope; fun_prop)]
  simp only [probeMixedKernel, sub_zero, mul_zero, sub_self, hz, zero_add, add_zero,
    probeTestSlope, add_mul]

private theorem probeSi_abs_le_input {v : ℝ} (hv : 0 ≤ v) : |probeSi v| ≤ v := by
  simpa [probeSi, Real.norm_eq_abs, abs_of_nonneg hv] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := v)
      (f := Real.sinc) (C := 1) (fun t _ => Real.abs_sinc_le_one t))

private theorem probeMixedKernel_test_center_error :
    ∃ K > (0 : ℝ), ∀ {B L : ℝ}, 0 ≤ B → 0 < L →
      |primeLogTest L (probeMixedKernel B L) - mertensCenter * probeSi (B * L)| ≤ K * B := by
  obtain ⟨D, hD, hR⟩ := logMertensRemainder_inverse_square
  let J := ∫ y in Ioi (0 : ℝ), |logMertensRemainder y|
  have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  refine ⟨D + 2 * J, by positivity, fun {B L} hB hL => ?_⟩
  let f := probeTestSlope B L
  have hf : Continuous f := by unfold f probeTestSlope; fun_prop
  have hb (y : ℝ) : |f y| ≤ 2 * B := by
    have hs (v : ℝ) : |B * Real.sinc v| ≤ B := by
      rw [abs_mul, abs_of_nonneg hB]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one v) hB
    unfold f probeTestSlope
    exact (abs_sub _ _).trans ((add_le_add (hs _) (hs _)).trans_eq (by ring))
  have he : |logMertensRemainder L * probeSi (B * L)| ≤ D * B := by
    have hr : |logMertensRemainder L| ≤ D / L :=
      (hR L hL.le).trans (div_le_div_of_nonneg_left hD.le hL (by nlinarith [sq_nonneg L]))
    rw [abs_mul]
    exact (mul_le_mul hr (probeSi_abs_le_input (mul_nonneg hB hL.le))
      (abs_nonneg _) (by positivity)).trans_eq (by field_simp [hL.ne'])
  have hi : IntervalIntegrable logMertensRemainder volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2
      (integrableOn_logMertensRemainder.mono_set (fun _ hy => hy.1))
  have hz : (∫ y in (0 : ℝ)..L, |logMertensRemainder y|) ≤ J := by
    rw [intervalIntegral.integral_of_le hL.le]
    exact setIntegral_mono_set integrableOn_logMertensRemainder.abs
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ hy => hy.1)
  have htail : |∫ y in (0 : ℝ)..L, logMertensRemainder y * f y| ≤ (2 * B) * J := calc
    _ ≤ ∫ y in (0 : ℝ)..L, |logMertensRemainder y * f y| :=
      intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ y in (0 : ℝ)..L, (2 * B) * |logMertensRemainder y| := by
      apply intervalIntegral.integral_mono_on hL.le (hi.mul_continuousOn hf.continuousOn).abs
        (hi.abs.const_mul _)
      intro y _
      rw [abs_mul, mul_comm (2 * B)]
      exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
  rw [probeMixedKernel_test_center_eq hL.le]
  change |(mertensCenter + logMertensRemainder L) * probeSi (B * L) -
    (∫ y in (0 : ℝ)..L, logMertensRemainder y * f y) - mertensCenter * probeSi (B * L)| ≤ _
  rw [add_mul, show ∀ u v w : ℝ, u + v - w - u = v - w by intros; ring]
  exact (abs_sub _ _).trans ((add_le_add he htail).trans_eq (by ring))

/-- The coefficient of the reciprocal logarithm in the prime energy. -/
def primeProbeFirstCorrection (q : ℝ) : ℝ :=
  mertensCenter * probeSi (2 * Real.pi * q) / Real.pi

/-- Uniform in the height and the nonnegative width. The arithmetic input
uses the centered Mertens estimate and the mean-square Fourier bound. -/
theorem primeProbeEnergyExcess_first_correction_error :
    ∃ K > (0 : ℝ), ∀ {T q : ℝ}, 1 < T → 0 ≤ q →
      |primeProbeEnergyExcess T q - primeProbeFirstCorrection q / Real.log T| ≤
        K * (q / (Real.log T) ^ 2) := by
  obtain ⟨A, hA, ha⟩ := probeMixedKernel_test_center_error
  obtain ⟨C, hC, hc⟩ := primeProbeFourierErrorEnergy_uniform
  refine ⟨2 * A + C, by positivity, fun {T q} hT hq => ?_⟩
  let L := Real.log T
  let B := 2 * Real.pi * q / L
  have hL : 0 < L := Real.log_pos hT
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he : B * L = 2 * Real.pi * q := div_mul_cancel₀ _ hL.ne'
  have hmix : primeProbeEnergyExcess T q - primeProbeFourierErrorEnergy T q =
      primeLogTest L (probeMixedKernel B L) / (Real.pi * L) :=
    primeProbeEnergyExcess_sub_fourier_eq hT hq
  let d := primeLogTest L (probeMixedKernel B L) - mertensCenter * probeSi (B * L)
  have hd : |d| ≤ A * B := ha hB hL
  have heq : primeProbeEnergyExcess T q - primeProbeFirstCorrection q / L =
      d / (Real.pi * L) + primeProbeFourierErrorEnergy T q := by
    dsimp only [d, primeProbeFirstCorrection]
    rw [sub_div, ← hmix, he, div_div]
    ring
  have hn : 0 ≤ primeProbeFourierErrorEnergy T q :=
    intervalIntegral.integral_nonneg hq (fun _ _ => sq_nonneg _)
  change |primeProbeEnergyExcess T q - primeProbeFirstCorrection q / L| ≤
    (2 * A + C) * (q / L ^ 2)
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos (mul_pos Real.pi_pos hL), abs_of_nonneg hn]
  calc
    _ ≤ (A * B) / (Real.pi * L) + C * (q / L ^ 2) :=
      add_le_add (div_le_div_of_nonneg_right hd (by positivity)) (hc hT hq)
    _ = _ := by
      dsimp only [B]
      field_simp [Real.pi_ne_zero, hL.ne'] <;> ring

theorem primeProbeEnergyExcess_first_correction_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => Real.log T * primeProbeEnergyExcess T q)
      atTop (𝓝 (primeProbeFirstCorrection q)) := by
  obtain ⟨K, _, h⟩ := primeProbeEnergyExcess_first_correction_error
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' _ (Real.tendsto_log_atTop.const_div_atTop (K * q))
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  have hL := Real.log_pos hT
  rw [Real.norm_eq_abs,
    show Real.log T * primeProbeEnergyExcess T q - primeProbeFirstCorrection q =
      Real.log T * (primeProbeEnergyExcess T q - primeProbeFirstCorrection q / Real.log T) by
        field_simp [hL.ne'], abs_mul, abs_of_pos hL]
  exact (mul_le_mul_of_nonneg_left (h hT hq) hL.le).trans_eq (by field_simp [hL.ne'])

end RiemannResearch.Analysis.MontgomeryPrimeTrace
