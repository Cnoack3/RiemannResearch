/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandEulerKernel
import RiemannResearch.Analysis.BandContourSplit

/-! # The contribution of the Euler edge to projected power above one

At physical frequency u the folded right edge is the real logarithmic
derivative on Re(s)=2 integrated against the complex phase. Its transform
contains both signs of each prime frequency. We estimate both, including
resonance. For |α| ≥ 1 the entire Euler amplitude is O(1/(|α| log T)).
Even its interaction with the full projected zero sum changes the normalized
power by at most this order. The height threshold is independent of α.
-/

noncomputable section
open MeasureTheory Filter Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap ZeroOrdinate

/-- The Euler edge in the folded ordinate contour. -/
def bandEulerAmplitude (T u : ℝ) : ℂ :=
  (1 / Real.pi : ℂ) * ∫ t in (1 : ℝ)..T, ZeroOrdinate.phase u t * ((rightLogDerivative t).re : ℂ)

/-- Unfolded Dirichlet transform before the real projection. -/
def bandEulerSeries (T u : ℝ) : ℂ :=
  ∑' n : ℕ, (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel 1 T (u - Real.log n)

private theorem phase_transform (T u : ℝ) :
    (∫ t in (1 : ℝ)..T, ZeroOrdinate.phase u t * rightLogDerivative t) = -bandEulerSeries T u := by
  have he := (rightLandauLine_eq_transform 1 T u).symm.trans (rightLandauLine_eq_kernel_tsum 1 T u)
  let c : ℂ := ((Real.exp (3 * u / 2) / (2 * Real.pi) : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  change c * GaussianFourierEndpoint.transform rightLogDerivative 1 T u =
    -c * bandEulerSeries T u at he
  have ht : GaussianFourierEndpoint.transform rightLogDerivative 1 T u = -bandEulerSeries T u := by
    apply mul_left_cancel₀ hc
    simpa only [neg_mul, mul_neg] using he
  rw [← ht, GaussianFourierEndpoint.transform]
  apply intervalIntegral.integral_congr
  intro t _
  have hp : ZeroOrdinate.phase u t = GaussianFourierEndpoint.phase u t := by
    unfold ZeroOrdinate.phase GaussianFourierEndpoint.phase
    rw [Complex.ofReal_mul]
    congr 1
    ring
  change ZeroOrdinate.phase u t * rightLogDerivative t =
    rightLogDerivative t * GaussianFourierEndpoint.phase u t
  rw [hp, mul_comm]

/-- The two prime frequencies in the folded contour have the same sign. -/
theorem bandEulerAmplitude_eq_series (T u : ℝ) :
    bandEulerAmplitude T u = -(1 / (2 * Real.pi) : ℂ) *
      (bandEulerSeries T u + conj (bandEulerSeries T (-u))) := by
  let f (v t : ℝ) := ZeroOrdinate.phase v t * rightLogDerivative t
  let z := Complex.conjCLE.toContinuousLinearMap
  have hf (v : ℝ) : Continuous (f v) := by
    exact (show Continuous (ZeroOrdinate.phase v) by unfold ZeroOrdinate.phase; fun_prop).mul
      rightLogDerivative_contDiff.continuous
  have hc : IntervalIntegrable (fun t => z (f (-u) t)) volume 1 T :=
    (z.continuous.comp (hf (-u))).intervalIntegrable 1 T
  have hpoint (t : ℝ) : ZeroOrdinate.phase u t * ((rightLogDerivative t).re : ℂ) =
      (1 / 2 : ℂ) * (f u t + z (f (-u) t)) := by
    change _ = (1 / 2 : ℂ) * (ZeroOrdinate.phase u t * rightLogDerivative t +
      conj (ZeroOrdinate.phase (-u) t * rightLogDerivative t))
    have hp : conj (ZeroOrdinate.phase (-u) t) = ZeroOrdinate.phase u t := by
      change star (ZeroOrdinate.phase (-u) t) = _
      rw [ZeroOrdinate.phase_neg, star_star]
    rw [map_mul, hp, ← mul_add, Complex.add_conj]
    push_cast
    ring
  have ht (v : ℝ) : (∫ t in (1 : ℝ)..T, f v t) = -bandEulerSeries T v := phase_transform T v
  unfold bandEulerAmplitude
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hf u).intervalIntegrable _ _) hc,
    z.intervalIntegral_comp_comm ((hf (-u)).intervalIntegrable _ _), ht u, ht (-u), map_neg]
  change (1 / Real.pi : ℂ) * ((1 / 2 : ℂ) *
    (-bandEulerSeries T u + -conj (bandEulerSeries T (-u)))) = _
  ring

theorem bandEulerAmplitude_high_bound :
    ∃ C > (0 : ℝ), ∀ {T u : ℝ}, 1 < T → Real.log T ≤ |u| → ‖bandEulerAmplitude T u‖ ≤ C / |u| := by
  obtain ⟨C, hC, hc⟩ := bandEuler_absolute_series_bound
  refine ⟨C / Real.pi, by positivity, fun {T u} hT hu => ?_⟩
  have h (v : ℝ) (hv : Real.log T ≤ |v|) : ‖bandEulerSeries T v‖ ≤ C / |v| := by
    let g (n : ℕ) : ℂ := (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel 1 T (v - Real.log n)
    have hs : Summable g := summable_mangoldtKernel 1 T (fun n => v - Real.log n)
    have hs' : Summable (fun n => ‖g n‖) := summable_norm_iff.mpr hs
    have hb : (∑' n, ‖g n‖) ≤ C / |v| := hc hT hv
    change ‖∑' n, g n‖ ≤ C / |v|
    exact (norm_tsum_le_tsum_norm hs').trans hb
  have hneg : ‖conj (bandEulerSeries T (-u))‖ ≤ C / |u| := by
    simpa only [Complex.norm_conj, abs_neg] using h (-u) (by rwa [abs_neg])
  have hπ : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by norm_cast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [bandEulerAmplitude_eq_series, norm_mul, norm_neg, hπ]
  calc
    _ ≤ (1 / (2 * Real.pi)) * (C / |u| + C / |u|) :=
      mul_le_mul_of_nonneg_left
        ((norm_add_le (bandEulerSeries T u) (conj (bandEulerSeries T (-u)))).trans
          (add_le_add (h u hu) hneg)) (by positivity)
    _ = _ := by ring

theorem bandEulerAmplitude_scaled_bound :
    ∃ C > (0 : ℝ), ∀ {T α : ℝ}, 1 < T → 1 ≤ |α| →
      ‖bandEulerAmplitude T (α * Real.log T)‖ ≤ C / (|α| * Real.log T) := by
  obtain ⟨C, hC, hc⟩ := bandEulerAmplitude_high_bound
  refine ⟨C, hC, fun {T α} hT hα => ?_⟩
  have he : |α * Real.log T| = |α| * Real.log T := by rw [abs_mul, abs_of_pos (Real.log_pos hT)]
  rw [← he]
  apply hc hT
  rw [he]
  exact le_mul_of_one_le_left (Real.log_pos hT).le hα

/-- Projected power with the signed right vertical term removed. -/
def withoutEulerPower (T α : ℝ) : ℝ :=
  ‖ordinateSum T (α * Real.log T) - bandEulerAmplitude T (α * Real.log T)‖ ^ 2

theorem withoutEulerPower_eq_contour {T : ℝ} (hT : 1 ≤ T) (α : ℝ) :
    withoutEulerPower T α =
      ‖ordinateAbelAmplitude inclusiveHorizontalArgument T (α * Real.log T) +
        (∫ t in (1 : ℝ)..T, ZeroOrdinate.phase (α * Real.log T) t * (mu t : ℂ))‖ ^ 2 := by
  rw [withoutEulerPower, ordinateSum_eq_horizontal_add_gamma_add_euler hT, bandEulerAmplitude,
    add_sub_cancel_right]

/-- The signed cross term and the Euler square together are small at every
high frequency, with an absolute constant uniform on the unbounded range. -/
theorem projectedZeroPower_euler_error :
    ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ α : ℝ, 1 ≤ |α| →
      |projectedZeroPower T α - withoutEulerPower T α| / unfoldedCutoff T ≤
        C / (|α| * Real.log T) := by
  obtain ⟨C, hC, h⟩ := bandEulerAmplitude_scaled_bound
  have hd : Tendsto unfoldedCutoff atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const (by positivity)
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  refine ⟨C * (4 + C), by positivity, ?_⟩
  filter_upwards [hn.eventually_lt_const (by norm_num : (1 : ℝ)<2), hd.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)]
    with T hcount hD hL hT
  intro α hα
  let D := unfoldedCutoff T
  let v := |α| * Real.log T
  let A := ordinateSum T (α * Real.log T)
  let E := bandEulerAmplitude T (α * Real.log T)
  have hv : 1 ≤ v := hL.trans (le_mul_of_one_le_left (Real.log_pos hT).le hα)
  have hE : ‖E‖ ≤ C / v := h hT hα
  have hEc : ‖E‖ ≤ C := hE.trans (div_le_self hC.le hv)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hA : ‖A‖ ≤ 2 * D := calc
    _ ≤ (Ncount 0 T : ℝ) := by
      simpa only [A, ordinateSum, ZeroOrdinate.phase_norm, realSum_one] using
        (ActualZeroOrdinate.norm_sum_le T (fun ρ => ZeroOrdinate.phase (α * Real.log T) ρ.im))
    _ ≤ _ := (div_le_iff₀ hD₀).mp hcount.le
  have hs : ‖A‖ + ‖A - E‖ ≤ (4 + C) * D := by
    have hCD : C ≤ C * D := le_mul_of_one_le_right hC.le hD
    linarith only [hA, norm_sub_le A E, hEc, hCD]
  rw [projectedZeroPower, bandContour_amplitude_eq_ordinateSum]
  change |‖A‖ ^ 2 - ‖A - E‖ ^ 2| / D ≤ C * (4 + C) / v
  apply (div_le_iff₀ hD₀).2
  calc
    _ ≤ ‖E‖ * (‖A‖ + ‖A - E‖) := by
      simpa only [sub_sub_cancel] using abs_norm_sq_sub_le A (A - E)
    _ ≤ (C / v) * ((4 + C) * D) := mul_le_mul hE hs (by positivity) (by positivity)
    _ = _ := by ring

open MarkedFourierTail TentFourierInversion

theorem continuous_bandEulerAmplitude (T : ℝ) : Continuous (bandEulerAmplitude T) := by
  let f := fun u t : ℝ => ZeroOrdinate.phase u t * ((rightLogDerivative t).re : ℂ)
  have hp : Continuous (fun x : ℝ × ℝ => ZeroOrdinate.phase x.1 x.2) := by
    unfold ZeroOrdinate.phase
    fun_prop
  have hf : Continuous (Function.uncurry f) :=
    hp.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      (rightLogDerivative_contDiff.continuous.comp continuous_snd)))
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hf 1 T)

private theorem filter_high_majorant (r : ℝ) {α : ℝ} (hα : 1 ≤ |α|) :
    zeroSumFilter r α ≤ (16 / Real.pi ^ 2) * (1 + α ^ 2)⁻¹ := by
  have ha : 1 ≤ α ^ 2 := by nlinarith [sq_abs α]
  have hf : zeroSumFilter r α * α ^ 2 ≤ 8 * (1 / Real.pi ^ 2) := by
    rw [zeroSumFilter, sub_mul, mul_assoc]
    linarith only [tentTransform_mul_sq_le r α,
      mul_nonneg (tentTransform_nonneg (2 * r) α) (sq_nonneg α)]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  have h := le_mul_of_one_le_right (zeroSumFilter_nonneg r α) ha
  calc
    _ ≤ 2 * (zeroSumFilter r α * α ^ 2) := by linarith
    _ ≤ 2 * (8 * (1 / Real.pi ^ 2)) := mul_le_mul_of_nonneg_left hf (by norm_num)
    _ = _ := by ring

/-- Removing the right vertical part changes the filtered power by a
vanishing amount in L¹ over every measurable subset above frequency one.
The bound is uniform in the filter width and needs no upper cutoff. -/
theorem projectedZeroPower_euler_integral_error :
    ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ (r : ℝ) (S : Set ℝ), MeasurableSet S →
      (∀ α ∈ S, 1 ≤ |α|) →
      (∫ α in S, zeroSumFilter r α *
        (|projectedZeroPower T α - withoutEulerPower T α| / unfoldedCutoff T)) ≤ C / Real.log T := by
  obtain ⟨C, hC, he⟩ := projectedZeroPower_euler_error
  let c := 16 / Real.pi ^ 2 * C
  let g := fun α : ℝ => (1 + α ^ 2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq
  have hg0 (α : ℝ) : 0 ≤ g α := by dsimp [g]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum : 0 ≤ ∫ α, g α := integral_nonneg hg0
  refine ⟨c * (∫ α, g α) + 1, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with T h hT
  intro r S hs hS
  have hL : 0 < Real.log T := Real.log_pos hT
  have hd : 0 < unfoldedCutoff T := by
    change 0 < T * Real.log T / (2 * Real.pi)
    exact div_pos (mul_pos (zero_lt_one.trans hT) hL) (by positivity)
  let f := fun α => |projectedZeroPower T α - withoutEulerPower T α| / unfoldedCutoff T
  have hf (α : ℝ) : 0 ≤ f α := div_nonneg (abs_nonneg _) hd.le
  have hm (α : ℝ) (ha : 1 ≤ |α|) : zeroSumFilter r α * f α ≤ c / Real.log T * g α := by
    have h1 : f α ≤ C / Real.log T := (h α ha).trans
      (div_le_div_of_nonneg_left hC.le hL (le_mul_of_one_le_left hL.le ha))
    calc
      _ ≤ (16 / Real.pi ^ 2 * (1 + α ^ 2)⁻¹) * (C / Real.log T) :=
        mul_le_mul (filter_high_majorant r ha) h1 (hf α) (by positivity)
      _ = _ := by unfold c g; ring
  have hfm : Measurable (fun α => zeroSumFilter r α * f α) := by
    have hw : Measurable (zeroSumFilter r) :=
      (measurable_const.mul (tentTransform_measurable r)).sub (tentTransform_measurable (2 * r))
    have hA : Continuous (fun α => ordinateSum T (α * Real.log T)) := by
      unfold ordinateSum ActualZeroOrdinate.sum ZeroOrdinate.phase
      fun_prop
    have hE : Continuous (fun α => bandEulerAmplitude T (α * Real.log T)) :=
      (continuous_bandEulerAmplitude T).comp (continuous_id.mul continuous_const)
    have hfc : Continuous f := by
      unfold f projectedZeroPower withoutEulerPower
      simp_rw [bandContour_amplitude_eq_ordinateSum]
      exact ((hA.norm.pow 2).sub ((hA.sub hE).norm.pow 2)).abs.div_const _
    exact hw.mul hfc.measurable
  have hfi : IntegrableOn (fun α => zeroSumFilter r α * f α) S := by
    apply ((hg.const_mul (c / Real.log T)).integrableOn).mono' hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hs] with α hα
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (zeroSumFilter_nonneg _ _) (hf α))]
    exact hm α (hS α hα)
  calc
    _ ≤ (∫ α in S, (c / Real.log T) * g α) := by
      apply integral_mono_ae hfi (hg.const_mul _).integrableOn
      filter_upwards [ae_restrict_mem hs] with α hα
      exact hm α (hS α hα)
    _ ≤ (∫ α, (c / Real.log T) * g α) := by
      apply setIntegral_le_integral (hg.const_mul _)
      exact Eventually.of_forall (fun α => mul_nonneg (div_nonneg hc hL.le) (hg0 α))
    _ = c * (∫ α, g α) / Real.log T := by rw [integral_const_mul]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hL.le

end RiemannResearch.Analysis.MontgomeryPrimeTrace
