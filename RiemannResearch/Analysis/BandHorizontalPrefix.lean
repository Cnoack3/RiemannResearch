/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandPlancherel
import RiemannResearch.Analysis.BandGamma

/-! # Uniform control of the inclusive horizontal prefix

The real right edge has a bounded primitive at frequency zero. Indeed its
nth prime-power mode has primitive bounded by 2/log n and the coefficients
are absolutely summable. Subtracting that primitive from the Riemann–von
Mangoldt discrepancy gives the inclusive horizontal argument up to an
additive constant. We use a measurable extension of this argument from
[1,∞) to ℝ. Its logarithmic height bound leads, by Plancherel, to a
normalized L² bound for its ordinary transform on every band. The Abel
amplitude of the horizontal contour has an additional frequency factor.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap ZeroOrdinate ActualZeroDiscrepancy
open PrimeCountingWindow IntegratedCountingPairing

theorem band_rightLine_bounded : ∃ K ≥ (0 : ℝ), ∀ a b : ℝ, ‖rightLandauLine a b 0‖ ≤ K := by
  let R := 2 / Real.log 2
  have hR : 0 < R := by unfold R; positivity
  have hs : 0 ≤ ∑' n, mangoldtSquareCoeff n := tsum_nonneg mangoldtSquareCoeff_nonneg
  refine ⟨1 / (2 * Real.pi) * ((∑' n, mangoldtSquareCoeff n) * R), by positivity, fun a b => ?_⟩
  let f := fun n : ℕ => (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel a b (-Real.log n)
  have h (n : ℕ) : ‖f n‖ ≤ mangoldtSquareCoeff n * R := by
    dsimp only [f]
    by_cases hn : 2 ≤ n
    · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hln := hl2.trans_le hl
      have hker := norm_finitePhaseKernel_le (neg_ne_zero.mpr hln.ne') a b
      rw [abs_neg, abs_of_pos hln] at hker
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mangoldtSquareCoeff_nonneg n)]
      exact mul_le_mul_of_nonneg_left (hker.trans (div_le_div_of_nonneg_left (by norm_num) hl2 hl))
        (mangoldtSquareCoeff_nonneg n)
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [mangoldtSquareCoeff]
  have h2 := summable_mangoldtSquareCoeff.mul_right R
  have h1 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h h2
  have hsum := (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum h h2)
  rw [tsum_mul_right] at hsum
  rw [rightLandauLine_eq_kernel_tsum]
  simp only [mul_zero, zero_div, Real.exp_zero, zero_sub, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

def bandHorizontalPrefix (t : ℝ) : ℝ := primePrefix 1 t - bandBulkPrimitive t

theorem bandHorizontalPrefix_eq {t : ℝ} (ht : 1 ≤ t) :
    bandHorizontalPrefix t = inclusiveHorizontalArgument t := primePrefix_sub_bulk ht

theorem bandHorizontalPrefix_measurable : Measurable bandHorizontalPrefix := by
  have h : Continuous bandBulkPrimitive :=
    continuous_iff_continuousAt.mpr fun t => (bandBulkPrimitive_deriv t).continuousAt
  unfold bandHorizontalPrefix
  simp_rw [bandContour_prefix_eq_count]
  exact ActualZeroDiscrepancy.count_monotone.measurable.sub h.measurable

theorem bandHorizontalPrefix_log_bound :
    ∃ K > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc (1 : ℝ) T,
      |bandHorizontalPrefix t| ≤ K * Real.log T := by
  obtain ⟨C, hC, hcount⟩ := exists_abs_discrepancy_le_log
  obtain ⟨R, hR, hright⟩ := band_rightLine_bounded
  let c := inclusiveHorizontalArgument 1 - discrepancy 1
  refine ⟨3 * C + |c| + 2 * R, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL
  intro t ht
  have htp : 0 ≤ t := zero_le_one.trans ht.1
  have hl := Real.log_le_log (show 0 < t + 4 by linarith) (show t + 4 ≤ T ^ 2 by nlinarith [ht.2])
  rw [Real.log_pow] at hl
  norm_num at hl
  have hct : |discrepancy t| ≤ 3 * C * Real.log T := (hcount t htp).trans (by
    have := mul_le_mul_of_nonneg_left (show 1 + Real.log (t + 4) ≤ 3 * Real.log T by linarith) hC.le
    linarith only [this])
  have hrt := (Complex.abs_re_le_norm _).trans (hright 1 t)
  have he := discrepancy_sub_eq_horizontal_add_right (a := 1) le_rfl ht.1
  rw [bandHorizontalPrefix_eq ht.1]
  have hc : |c| + 2 * R ≤ (|c| + 2 * R) * Real.log T := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ |c| + 2 * R)
  have hh := abs_le.mp hct
  have rr := abs_le.mp hrt
  have hcc : -|c| ≤ c ∧ c ≤ |c| := abs_le.mp (le_refl |c|)
  have heq : inclusiveHorizontalArgument t =
      discrepancy t + c - 2 * (rightLandauLine 1 t 0).re := by
    dsimp only [c]; linarith only [he]
  rw [heq, abs_le]
  constructor <;> linarith only [hh.1, hh.2, rr.1, rr.2, hcc.1, hcc.2, hc]

theorem bandTransform_continuous_of_bounded {f : ℝ → ℝ} (hf : Measurable f)
    {a b E : ℝ} (hab : a ≤ b) (he : ∀ t ∈ Ioc a b, |f t| ≤ E) (T : ℝ) :
    Continuous (bandTransform f a b T) := by
  refine continuous_iff_continuousAt.mpr fun α => ?_
  unfold ContinuousAt bandTransform
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => E)
  · refine Eventually.of_forall fun β => ?_
    have hp : Continuous (ZeroOrdinate.phase (β * Real.log T)) := by
      unfold ZeroOrdinate.phase
      fun_prop
    exact (hp.measurable.mul (Complex.continuous_ofReal.measurable.comp hf)).aestronglyMeasurable
  · refine Eventually.of_forall fun β => Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hab] at ht
    simpa only [norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs] using he t ht
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t _ => ?_
    exact (show Continuous (fun β : ℝ => ZeroOrdinate.phase (β * Real.log T) t * (f t : ℂ)) by
      unfold ZeroOrdinate.phase; fun_prop).tendsto α

def bandPrefixTransform (T α : ℝ) : ℂ := bandTransform bandHorizontalPrefix 1 T T α

theorem bandPrefixTransform_bounds :
    ∃ K > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      (∀ t ∈ Icc (1 : ℝ) T, |bandHorizontalPrefix t| ≤ K * Real.log T) ∧
      Continuous (bandPrefixTransform T) ∧
      ∀ B : ℝ, 0 ≤ B → (∫ α in (-B)..B, ‖bandPrefixTransform T α‖ ^ 2) ≤
        (2 * Real.pi * K) ^ 2 * flatBandMass T := by
  obtain ⟨K, hK, hb⟩ := bandHorizontalPrefix_log_bound
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with T hbound hT
  have he := fun t (ht : t ∈ Ioc (1 : ℝ) T) => hbound t ⟨ht.1.le, ht.2⟩
  have hL := Real.log_pos hT
  have hs : 0 < unfoldingScale T := by unfold unfoldingScale; positivity
  refine ⟨hbound, bandTransform_continuous_of_bounded bandHorizontalPrefix_measurable hT.le he T,
    fun B hB => ?_⟩
  have hsq : (∫ t in (1 : ℝ)..T, bandHorizontalPrefix t ^ 2) ≤ (K * Real.log T) ^ 2 * T := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := T)
      (f := fun t => bandHorizontalPrefix t ^ 2) (C := (K * Real.log T) ^ 2) (fun t ht => by
        rw [uIoc_of_le hT.le] at ht
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (he t ht) 2)
    rw [abs_of_nonneg (sub_nonneg.mpr hT.le), Real.norm_eq_abs] at hh
    exact ((le_abs_self _).trans hh).trans (by nlinarith only [sq_nonneg (K * Real.log T)])
  calc
    _ ≤ (∫ t in (1 : ℝ)..T, bandHorizontalPrefix t ^ 2) / unfoldingScale T :=
      bandTransform_energy_le bandHorizontalPrefix_measurable hT.le he hT hB
    _ ≤ (K * Real.log T) ^ 2 * T / unfoldingScale T := div_le_div_of_nonneg_right hsq hs.le
    _ = _ := by unfold unfoldingScale flatBandMass; field_simp

theorem bandPrefix_abel_eq {T : ℝ} (hT : 1 ≤ T) (α : ℝ) :
    ordinateAbelAmplitude inclusiveHorizontalArgument T (α * Real.log T) =
      (bandHorizontalPrefix T : ℂ) * phase (α * Real.log T) T -
      (bandHorizontalPrefix 1 : ℂ) * phase (α * Real.log T) 1 -
      bandPrefixTransform T α * (((α * Real.log T : ℝ) : ℂ) * Complex.I) := by
  have he : ordinateAbelAmplitude bandHorizontalPrefix T (α * Real.log T) =
      ordinateAbelAmplitude inclusiveHorizontalArgument T (α * Real.log T) := by
    apply ordinateAbelAmplitude_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact bandHorizontalPrefix_eq ht.1
  rw [← he]
  unfold ordinateAbelAmplitude abelPairing bandPrefixTransform bandTransform ordinateWaveDerivative
  rw [← intervalIntegral.integral_mul_const]
  have hp (t : ℝ) : (bandHorizontalPrefix t : ℂ) *
      (phase (α * Real.log T) t * (((α * Real.log T : ℝ) : ℂ) * Complex.I)) =
      phase (α * Real.log T) t * (bandHorizontalPrefix t : ℂ) *
        (((α * Real.log T : ℝ) : ℂ) * Complex.I) := by ring
  simp only [hp]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
