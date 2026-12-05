/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomerySampledArgumentError
import RiemannResearch.Analysis.DemodulatedPrimeRightEdge

/-!
# The signed right Landau edge sampled at actual zeros

In the forward microscopic windows, the absolutely convergent prime series
on the line Re(s)=2 contributes a vanishing signed mean. This counts all
analytic copies and clips each window to the original cutoff. The estimate
applies to the complete prime series before horizontal integration.

Source: the signed prime contour comparison, using the repository's exact
Landau right line and local window convention.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap ZeroOrdinate

/-- Complete signed right-line reading over the clipped forward windows,
normalized by the unfolded cutoff. -/
def sampledRightLandauLine (T q : ℝ) : ℝ :=
  (∑ i : Copies T, (rightLandauLine (copyOrdinate T i)
    (min T (copyOrdinate T i + q / unfoldingScale T)) 0).re) / unfoldedCutoff T

theorem norm_rightLandauLine_zero_le_length (a b : ℝ) :
    ‖rightLandauLine a b 0‖ ≤ (∑' n, mangoldtSquareCoeff n) * |b - a| / (2 * Real.pi) := by
  let f := fun n : ℕ => (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel a b (-Real.log n)
  have h (n : ℕ) : ‖f n‖ ≤ mangoldtSquareCoeff n * |b - a| := by
    dsimp only [f]
    rw [norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg n)]
    exact mul_le_mul_of_nonneg_left (norm_finitePhaseKernel_le_abs_length _ _ _)
      (mangoldtSquareCoeff_nonneg n)
  have h2 := summable_mangoldtSquareCoeff.mul_right |b - a|
  have h1 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h h2
  have hsum := (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum h h2)
  rw [tsum_mul_right] at hsum
  rw [rightLandauLine_eq_kernel_tsum]
  simp only [mul_zero, zero_div, Real.exp_zero, zero_sub, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  calc
    _ ≤ 1 / (2 * Real.pi) * ((∑' n, mangoldtSquareCoeff n) * |b-a|) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem sampledRightLandauLine_bound {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    |sampledRightLandauLine T q| ≤
      ((Ncount 0 T : ℝ) / unfoldedCutoff T) * (∑' n, mangoldtSquareCoeff n) *
        (q / Real.log T) := by
  have hT0 := zero_lt_one.trans hT
  have hlog := Real.log_pos hT
  have hD : 0 < unfoldedCutoff T := div_pos (mul_pos hT0 hlog) (by positivity)
  have hL : 0 < unfoldingScale T := div_pos hlog (by positivity)
  let C := ∑' n, mangoldtSquareCoeff n
  have hC : 0 ≤ C := tsum_nonneg mangoldtSquareCoeff_nonneg
  let a := copyOrdinate T
  let b (i : Copies T) := min T (a i + q / unfoldingScale T)
  have hrow (i : Copies T) : |(rightLandauLine (a i) (b i) 0).re| ≤ C * (q / Real.log T) := by
    have hab : a i ≤ b i := le_min (mem_cutoff.mp i.1.property).2.2
      (le_add_of_nonneg_right (div_nonneg hq hL.le))
    have hlen : |b i - a i| ≤ q / unfoldingScale T := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      dsimp only [b]
      linarith only [min_le_right T (a i + q / unfoldingScale T)]
    calc
      _ ≤ ‖rightLandauLine (a i) (b i) 0‖ := Complex.abs_re_le_norm _
      _ ≤ C * |b i - a i| / (2 * Real.pi) := norm_rightLandauLine_zero_le_length _ _
      _ ≤ C * (q / unfoldingScale T) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hC) (by positivity)
      _ = _ := by unfold unfoldingScale; field_simp
  rw [sampledRightLandauLine, abs_div, abs_of_pos hD]
  have h := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Copies T))) => hrow i))
  rw [Finset.sum_const, Finset.card_univ, card_copies, nsmul_eq_mul] at h
  exact (div_le_div_of_nonneg_right h hD.le).trans_eq (by dsimp only [C]; ring)

/-- A single signed contour edge is negligible even when the unfolded width
grows, provided its physical length tends to zero. -/
theorem sampledRightLandauLine_moving_tendsto_zero {q : ℝ → ℝ}
    (hq : ∀ᶠ T in atTop, 0 ≤ q T)
    (hlim : Tendsto (fun T => q T / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => sampledRightLandauLine T (q T)) atTop (𝓝 0) := by
  have hN : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  have h := (hN.mul_const (∑' n, mangoldtSquareCoeff n)).mul hlim
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_gt_atTop (1 : ℝ), hq] with T hT hqT
  simpa only [Real.norm_eq_abs] using sampledRightLandauLine_bound hT hqT

theorem sampledRightLandauLine_tendsto_zero (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => sampledRightLandauLine T q) atTop (𝓝 0) :=
  sampledRightLandauLine_moving_tendsto_zero (Eventually.of_forall (fun _ => hq))
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)

end RiemannResearch.Analysis.MontgomeryPrimeTrace
