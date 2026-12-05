/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroSumProbeCorrection
import RiemannResearch.Analysis.ZeroSumProbeDualPole

/-! # The first correction for the gamma integral minus the zero transform

After removal of the two Mellin poles, the gamma integral minus the
absolutely convergent transform of the full nontrivial zero multiset
has coefficient mertensCenter − 1 at order 1/log T. The estimate applies
to their difference and keeps the actual real parts of all roots.
-/

noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators

def primeProbeGamma (T u : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ,
    mangoldtMellin ⌊T⌋₊ (primeProbeMultiplier T u) (1/2 + Complex.I * r) *
      (EF.gammaBracket r : ℂ)

def primeProbeZeroSum (T u : ℝ) : ℂ :=
  ∑' ρ, mangoldtZeroTerm ⌊T⌋₊ (primeProbeMultiplier T u) ρ

theorem primeProbeGamma_sub_zeroSum (T u : ℝ) :
    primeProbeGamma T u - primeProbeZeroSum T u =
      primeProbeNonprincipal T u - primeProbeDualPole T u := by
  rw [primeProbeNonprincipal_eq]
  unfold primeProbeDualPole primeProbeGamma primeProbeZeroSum
  ring

theorem primeProbeGamma_sub_zeroSum_first_correction_error :
    ∃ K > (0 : ℝ), ∀ {T : ℝ}, 2 ≤ T → ∀ u : ℝ,
      ‖(primeProbeGamma T u - primeProbeZeroSum T u) -
        (((mertensCenter - 1) / Real.log T : ℝ) : ℂ)‖ ≤
          K * (1 + |u|) / Real.log T ^ 2 := by
  obtain ⟨K, hK, hbound⟩ := primeProbeNonprincipal_first_correction_error
  refine ⟨K + 5 + 2 * Real.pi, by positivity, fun {T} hT u => ?_⟩
  let L := Real.log T
  have he : (primeProbeGamma T u - primeProbeZeroSum T u) -
      (((mertensCenter - 1) / L : ℝ) : ℂ) =
      (primeProbeNonprincipal T u - ((mertensCenter / L : ℝ) : ℂ)) -
        (primeProbeDualPole T u - ((L⁻¹ : ℝ) : ℂ)) := by
    rw [primeProbeGamma_sub_zeroSum, sub_div, one_div, Complex.ofReal_sub]
    ring
  change ‖(primeProbeGamma T u - primeProbeZeroSum T u) -
      (((mertensCenter - 1) / L : ℝ) : ℂ)‖ ≤
        (K + 5 + 2 * Real.pi) * (1 + |u|) / L ^ 2
  rw [he]
  calc
    _ ≤ K * (1 + |u|) / L ^ 2 + (5 + 2 * Real.pi * |u|) / L ^ 2 :=
      (norm_sub_le _ _).trans (add_le_add (hbound hT u) (primeProbeDualPole_error hT u))
    _ ≤ _ := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [Real.pi_pos, abs_nonneg u]

theorem primeProbeGamma_sub_zeroSum_log_tendsto_moving {u : ℝ → ℝ}
    (hu : Tendsto (fun T : ℝ => |u T| / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (Real.log T : ℂ) * (primeProbeGamma T (u T) - primeProbeZeroSum T (u T)))
      atTop (𝓝 ((mertensCenter - 1 : ℝ) : ℂ)) := by
  obtain ⟨K, _, hbound⟩ := primeProbeGamma_sub_zeroSum_first_correction_error
  have hz : Tendsto (fun T : ℝ => K * (1 / Real.log T + |u T| / Real.log T)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using ((Real.tendsto_log_atTop.const_div_atTop 1).add hu).const_mul K
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  let L := Real.log T
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLc := Complex.ofReal_ne_zero.mpr hL.ne'
  let z := primeProbeGamma T (u T) - primeProbeZeroSum T (u T)
  let c := mertensCenter - 1
  have he : (L : ℂ) * z - (c : ℂ) = (L : ℂ) * (z - ((c / L : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div]
    field_simp
  change ‖(L : ℂ) * z - (c : ℂ)‖ ≤ K * (1 / L + |u T| / L)
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  calc
    _ ≤ L * (K * (1 + |u T|) / L ^ 2) := mul_le_mul_of_nonneg_left (hbound hT (u T)) hL.le
    _ = _ := by field_simp

theorem primeProbeGamma_sub_zeroSum_log_tendsto (u : ℝ) :
    Tendsto (fun T : ℝ => (Real.log T : ℂ) * (primeProbeGamma T u - primeProbeZeroSum T u))
      atTop (𝓝 ((mertensCenter - 1 : ℝ) : ℂ)) :=
  primeProbeGamma_sub_zeroSum_log_tendsto_moving (u := fun _ => u)
    (Real.tendsto_log_atTop.const_div_atTop |u|)

end RiemannResearch.Analysis.MontgomeryPrimeTrace
