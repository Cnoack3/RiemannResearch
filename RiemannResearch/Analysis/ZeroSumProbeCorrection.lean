/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroSumProbePole
import RiemannResearch.Analysis.MontgomeryPrimeProbeLogSpectrum

/-! # The Mertens correction in the explicit formula for the prime probe

Removing the transform at the pole s = 1 leaves the transform at s = 0,
the gamma integral and the negative sum over actual complex zeros. Their
combined first-order coefficient is the signed Mertens constant. The
remainder estimate is uniform in real frequency and costs one factor
1 + |u|. This follows from the centered Abel formula on the prime side
and the cutoff estimate at s = 1. It makes no estimate for the sum of
zeros taken in isolation.
-/

noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter MeasureTheory Set ZeroOrdinate Zeta23
open scoped Topology BigOperators

def primeProbeNonprincipal (T u : ℝ) : ℂ := explicitZeroProbe T u - primeProbePole T u

theorem primeProbeNonprincipal_eq (T u : ℝ) :
    primeProbeNonprincipal T u = mangoldtMellin ⌊T⌋₊ (primeProbeMultiplier T u) 0 +
      (1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ,
        mangoldtMellin ⌊T⌋₊ (primeProbeMultiplier T u) (1/2 + Complex.I * r) *
          (EF.gammaBracket r : ℂ)) -
      ∑' ρ, mangoldtZeroTerm ⌊T⌋₊ (primeProbeMultiplier T u) ρ := by
  unfold primeProbeNonprincipal explicitZeroProbe primeProbePole mangoldtPoleGamma
  ring

private theorem log_discrepancy_center_error :
    ∃ D > (0 : ℝ), ∃ J ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ t : ℝ,
      ‖primeLogDiscrepancy L t - (mertensCenter : ℂ)‖ ≤ D / L + |t| * J := by
  obtain ⟨D, hD, hR⟩ := logMertensRemainder_inverse_square
  let J := ∫ y in Ioi (0 : ℝ), |logMertensRemainder y|
  have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  refine ⟨D, hD, J, hJ, fun {L} hL t => ?_⟩
  let F := ∫ y in (0 : ℝ)..L, (logMertensRemainder y : ℂ) * phase y t
  have hF : ‖F‖ ≤ J := calc
    _ ≤ ∫ y in (0 : ℝ)..L, ‖(logMertensRemainder y : ℂ) * phase y t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hL.le
    _ = ∫ y in (0 : ℝ)..L, |logMertensRemainder y| := by
      simp only [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ J := by
      rw [intervalIntegral.integral_of_le hL.le]
      exact setIntegral_mono_set integrableOn_logMertensRemainder.abs
        (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ hy => hy.1)
  have hRL : |logMertensRemainder L| ≤ D / L :=
    (hR L hL.le).trans (div_le_div_of_nonneg_left hD.le hL (by nlinarith [sq_nonneg L]))
  have he : primeLogDiscrepancy L t - (mertensCenter : ℂ) =
      (logMertensRemainder L : ℂ) * phase L t - ((t : ℂ) * Complex.I) * F := by
    rw [primeLogDiscrepancy_abel hL]
    unfold F
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, phase_norm, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add hRL (mul_le_mul_of_nonneg_left hF (abs_nonneg _))

theorem primeProbeNonprincipal_scaled_error :
    ∃ K > (0 : ℝ), ∀ {T : ℝ}, 2 ≤ T → ∀ u : ℝ,
      ‖(Real.log T : ℂ) * primeProbeNonprincipal T u - (mertensCenter : ℂ)‖ ≤
        K * (1 + |u|) / Real.log T := by
  obtain ⟨D, hD, J, hJ, hbound⟩ := log_discrepancy_center_error
  refine ⟨D + 2 * Real.pi * J + 4, by positivity, fun {T} hT u => ?_⟩
  let L := Real.log T
  let t := 2 * Real.pi * u / L
  have hTp : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLT : L ≤ T := (Real.log_le_sub_one_of_pos hTp).trans (by linarith)
  have ht : L * t / (2 * Real.pi) = u := by dsimp [t]; field_simp
  have he : (L : ℂ) * primeProbeNonprincipal T u - (mertensCenter : ℂ) =
      (primeLogDiscrepancy L t - (mertensCenter : ℂ)) -
        (L : ℂ) * (primeProbePole T u - primeContinuumProbe u) := by
    rw [primeLogDiscrepancy_eq_scaled hL, ht, show Real.exp L = T from Real.exp_log hTp,
      primeFourierProbe_eq_explicitZeroProbe, primeProbeNonprincipal]
    ring
  have hp : ‖(L : ℂ) * (primeProbePole T u - primeContinuumProbe u)‖ ≤ 4 / L := calc
    _ = L * ‖primeProbePole T u - primeContinuumProbe u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    _ ≤ L * (4 / (T * L)) := mul_le_mul_of_nonneg_left (primeProbePole_error hT u) hL.le
    _ = 4 / T := by field_simp
    _ ≤ 4 / L := div_le_div_of_nonneg_left (by norm_num) hL hLT
  change ‖(L : ℂ) * primeProbeNonprincipal T u - (mertensCenter : ℂ)‖ ≤
    (D + 2 * Real.pi * J + 4) * (1 + |u|) / L
  rw [he]
  calc
    _ ≤ D / L + |t| * J + 4 / L :=
      (norm_sub_le _ _).trans (add_le_add (hbound hL t) hp)
    _ = (D + 2 * Real.pi * J * |u| + 4) / L := by
      dsimp only [t]
      rw [abs_div, abs_of_pos hL, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hL.le
      nlinarith [show 0 ≤ 2 * Real.pi * J by positivity,
        show 0 ≤ (D + 4) * |u| by positivity]

/-- The coefficient is independent of the frequency. The error estimate
holds for every T ≥ 2 and all real u with the same constant. -/
theorem primeProbeNonprincipal_first_correction_error :
    ∃ K > (0 : ℝ), ∀ {T : ℝ}, 2 ≤ T → ∀ u : ℝ,
      ‖primeProbeNonprincipal T u - ((mertensCenter / Real.log T : ℝ) : ℂ)‖ ≤
        K * (1 + |u|) / Real.log T ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := primeProbeNonprincipal_scaled_error
  refine ⟨K, hK, fun {T} hT u => ?_⟩
  let L := Real.log T
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLc := Complex.ofReal_ne_zero.mpr hL.ne'
  have he : primeProbeNonprincipal T u - ((mertensCenter / L : ℝ) : ℂ) =
      ((L : ℂ) * primeProbeNonprincipal T u - (mertensCenter : ℂ)) / (L : ℂ) := by
    rw [Complex.ofReal_div]
    field_simp
  change ‖primeProbeNonprincipal T u - ((mertensCenter / L : ℝ) : ℂ)‖ ≤ K * (1 + |u|) / L ^ 2
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, pow_two, ← div_div]
  exact div_le_div_of_nonneg_right (hbound hT u) hL.le

theorem primeProbeNonprincipal_log_tendsto_moving {u : ℝ → ℝ}
    (hu : Tendsto (fun T : ℝ => |u T| / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (Real.log T : ℂ) * primeProbeNonprincipal T (u T))
      atTop (𝓝 (mertensCenter : ℂ)) := by
  obtain ⟨K, _, hbound⟩ := primeProbeNonprincipal_scaled_error
  have hz : Tendsto (fun T : ℝ => K * (1 / Real.log T + |u T| / Real.log T)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using ((Real.tendsto_log_atTop.const_div_atTop 1).add hu).const_mul K
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  exact (hbound hT (u T)).trans_eq (by ring)

theorem primeProbeNonprincipal_log_tendsto (u : ℝ) :
    Tendsto (fun T : ℝ => (Real.log T : ℂ) * primeProbeNonprincipal T u)
      atTop (𝓝 (mertensCenter : ℂ)) :=
  primeProbeNonprincipal_log_tendsto_moving (u := fun _ => u)
    (Real.tendsto_log_atTop.const_div_atTop |u|)

end RiemannResearch.Analysis.MontgomeryPrimeTrace
