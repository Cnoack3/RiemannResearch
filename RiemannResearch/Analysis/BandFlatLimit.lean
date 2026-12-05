/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandGamma

/-! # The coherent frequency-zero atom on every fixed band

The normalized filter energy of the flat density tends to 4r² at all
fixed positive band radii. Under dilation by the total unfolded length
the square of the flat amplitude becomes the integrable unit tent
transform. This furnishes a single dominator across all heights.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MarkedFourierTail TentFourierInversion TentFourierIntegral

private theorem flatTent_mass {q : ℝ} (hq : 0 ≤ q) : (∫ a : ℝ, tentTransform q a) = q := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal (μ := volume) (f := tentTransform q)]
  simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    tent, abs_zero, sub_zero, max_eq_left hq] using integral_tentTransform_phase q hq 0

private def flatKernel (r B T x : ℝ) : ℝ :=
  (Ioo (-B) B).indicator (zeroSumFilter r) (x / flatBandMass T) * tentTransform 1 x

private theorem flatKernel_rescale {T : ℝ} (hT : 1 < T) (r B : ℝ) :
    flatBandEnergy T r B = ∫ x, flatKernel r B T x := by
  let D := flatBandMass T
  have hD : 0 < D := flatBandMass_pos hT
  let g := fun α => zeroSumFilter r α * ‖flatBandAmplitude T α‖ ^ 2
  have hnorm (α : ℝ) : ‖flatBandAmplitude T α‖ ^ 2 = D ^ 2 * tentTransform 1 (D * α) := by
    rw [flatBandAmplitude_norm_sq hT, flatTent_eq_sinc, flatTent_eq_sinc]
    simp only [one_pow, mul_one, one_mul, mul_assoc, D]
  have he (α : ℝ) : (Ioo (-B) B).indicator g α = D ^ 2 * flatKernel r B T (D * α) := by
    unfold flatKernel
    rw [show D * α / flatBandMass T = α by change D * α / D = α; field_simp]
    by_cases h : α ∈ Ioo (-B) B
    · rw [indicator_of_mem h, indicator_of_mem h]
      dsimp only [g]
      rw [hnorm]
      ring
    · simp [indicator_of_notMem h]
  change (∫ α in Ioo (-B) B, g α) / D = _
  rw [← integral_indicator measurableSet_Ioo]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hD), smul_eq_mul]
  field_simp

theorem flatBandEnergy_tendsto (r : ℝ) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun T : ℝ => flatBandEnergy T r B) atTop (𝓝 (4 * r ^ 2)) := by
  have hi : Integrable (tentTransform 1) := (tentTransform_integrable_complex 1).re
  have hlim : Tendsto (fun T : ℝ => ∫ x, flatKernel r B T x) atTop
      (𝓝 (∫ x, (4 * r ^ 2) * tentTransform 1 x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => (8 * r ^ 2) * tentTransform 1 x)
    · refine Eventually.of_forall fun T => ?_
      exact ((((flatFilter_continuous r).measurable.indicator measurableSet_Ioo).comp
        (measurable_id.div_const (flatBandMass T))).mul
        (tentTransform_measurable 1)).aestronglyMeasurable
    · refine Eventually.of_forall fun T => Eventually.of_forall fun x => ?_
      by_cases h : x / flatBandMass T ∈ Ioo (-B) B
      · rw [flatKernel, indicator_of_mem h, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (zeroSumFilter_nonneg _ _) (tentTransform_nonneg _ _))]
        exact mul_le_mul_of_nonneg_right (flatFilter_le _ _) (tentTransform_nonneg _ _)
      · rw [flatKernel, indicator_of_notMem h, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) (tentTransform_nonneg _ _)
    · exact hi.const_mul _
    · refine Eventually.of_forall fun x => ?_
      have hx := flatBandMass_atTop.const_div_atTop x
      have hw := (((flatFilter_continuous r).tendsto 0).comp hx).mul_const (tentTransform 1 x)
      rw [flatFilter_zero] at hw
      apply hw.congr'
      have hm : Ioo (-B) B ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hB) hB
      filter_upwards [hx.eventually hm] with T hT
      change x / flatBandMass T ∈ Ioo (-B) B at hT
      simp only [flatKernel, indicator_of_mem hT, Function.comp_apply]
  rw [integral_const_mul, flatTent_mass (zero_le_one : (0 : ℝ) ≤ 1), mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact (flatKernel_rescale hT r B).symm

theorem flatBandAmplitude_energy_le {T B : ℝ} (hT : 1 < T) (hB : 0 ≤ B) :
    (∫ α in (-B)..B, ‖flatBandAmplitude T α‖ ^ 2) ≤ flatBandMass T := by
  simp_rw [flatBandAmplitude_norm_sq hT]
  rw [intervalIntegral.integral_of_le (neg_le_self hB)]
  calc
    _ ≤ ∫ α : ℝ, tentTransform (flatBandMass T) α :=
      setIntegral_le_integral (tentTransform_integrable_complex _).re
        (Eventually.of_forall fun α => tentTransform_nonneg _ α)
    _ = flatBandMass T := flatTent_mass (flatBandMass_pos hT).le

theorem flatBandAmplitude_annulus_tendsto (r : ℝ) {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    Tendsto (fun T : ℝ => flatBandEnergy T r B - flatBandEnergy T r b) atTop (𝓝 0) := by
  simpa using (flatBandEnergy_tendsto r hB).sub (flatBandEnergy_tendsto r hb)

end RiemannResearch.Analysis.MontgomeryPrimeTrace
