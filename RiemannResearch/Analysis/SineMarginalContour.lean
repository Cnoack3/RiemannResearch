/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.SineFredholmSurvival
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.OrdinateLagPhase
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp

/-! # Uniform contour error for the canonical first-spacing law

Source: the Pareto–Mellin contour question, using the measure constructed
in SinePalmMarginal. The exact tail formula yields an exponentially small
model error independent of the Fourier frequency.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open Set SinePalmGapBlockSieve PrimeCountingWindow SinePalmFirstGapContour
open OrdinateLagPhase DyadicFirstGapContour

/-- The contour for the canonical Fredholm law is a clipped characteristic
function. There is no hypothesis on an infinite sequence of points. -/
theorem canonical_clipped (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    fredholmIntegral ξ R = ∫ g, phase ξ (min g R) ∂sineFirstGapLaw := by
  have hp : ∀ᵐ g ∂(sineFirstGapLaw : Measure ℝ), 0 ≤ g := by
    apply ae_iff.mpr
    exact measure_mono_null (fun y hy => (lt_of_not_ge hy).le) sineFirstGapLaw_Iic_zero
  have he : (∫ u in (0 : ℝ)..R, (palmTwoGapVoid 0 u : ℂ) * phase ξ u) =
      ∫ u in (0 : ℝ)..R, ((sineFirstGapLaw : Measure ℝ).real (Ioi u) : ℂ) * phase ξ u := by
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro u hu
    change (palmTwoGapVoid 0 u : ℂ) * phase ξ u =
      ((sineFirstGapLaw : Measure ℝ).real (Ioi u) : ℂ) * phase ξ u
    rw [sineFirstGapLaw_survival hu.1.le]
  rw [fredholmIntegral,he]
  exact probability_tail_integral sineFirstGapLaw hp ξ hR

/-- The exact truncation remainder, including its phase. -/
theorem canonical_remainder (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    charFun (sineFirstGapLaw : Measure ℝ) ξ - fredholmIntegral ξ R =
      ∫ y in Ioi R, phase ξ y - phase ξ R ∂sineFirstGapLaw := by
  have hc : Continuous (phase ξ) := by unfold phase; fun_prop
  have he : charFun (sineFirstGapLaw : Measure ℝ) ξ = ∫ y, phase ξ y ∂sineFirstGapLaw := by
    rw [charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with y
    simp only [phase,Complex.ofReal_mul,mul_comm Complex.I]
  have hi (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun y => phase ξ (f y)) (sineFirstGapLaw : Measure ℝ) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (hc.comp hf).aestronglyMeasurable 1
    exact ae_of_all _ fun _ => (norm_phase _ _).le
  have hu : Integrable (phase ξ) (sineFirstGapLaw : Measure ℝ) := hi id continuous_id
  rw [he,canonical_clipped ξ hR,← integral_sub hu (hi (fun y => min y R)
    (continuous_id.min continuous_const)),← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : R < y
  · rw [indicator_of_mem (mem_Ioi.mpr h),min_eq_right h.le]
  · rw [indicator_of_notMem (mt mem_Ioi.mp h),min_eq_left (le_of_not_gt h),sub_self]

/-- Uniform in all real frequencies, including frequencies growing with R. -/
theorem canonical_error (ξ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ‖charFun (sineFirstGapLaw : Measure ℝ) ξ - fredholmIntegral ξ R‖ ≤
      2 * palmTwoGapVoid 0 R := by
  rw [canonical_remainder ξ hR]
  calc
    _ ≤ ∫ _ in Ioi R, (2:ℝ) ∂sineFirstGapLaw := by
      apply norm_integral_le_of_norm_le (integrable_const 2)
      apply ae_of_all
      intro y
      exact (norm_sub_le _ _).trans_eq (by rw [norm_phase,norm_phase]; norm_num)
    _ = _ := by rw [setIntegral_const,smul_eq_mul,sineFirstGapLaw_survival hR,mul_comm]

theorem canonical_exponential (ξ : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ‖charFun (sineFirstGapLaw : Measure ℝ) ξ - fredholmIntegral ξ R‖ ≤
      2 * Real.exp (1-R) :=
  (canonical_error ξ (zero_le_one.trans hR)).trans
    (mul_le_mul_of_nonneg_left (palm_survival_exp_bound hR) (by norm_num))

theorem canonical_tendsto (ξ : ℝ) (R : ℝ → ℝ) (hR : Tendsto R atTop atTop) :
    Tendsto (fun T => fredholmIntegral ξ (R T)) atTop
      (𝓝 (charFun (sineFirstGapLaw : Measure ℝ) ξ)) := by
  have hh := (palm_survival_tendsto.comp hR).const_mul 2
  rw [mul_zero] at hh
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ => norm_nonneg _) ?_ hh)
  filter_upwards [hR.eventually_ge_atTop 0] with T ht
  rw [norm_sub_rev]
  exact canonical_error ξ ht

theorem canonical_iff_signed (R : ℝ → ℝ) (hR : Tendsto R atTop atTop) :
    Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) ↔ ∀ ξ : ℝ,
      Tendsto (fun T => signedFredholmDifference T ξ (R T)) atTop (𝓝 0) := by
  simp_rw [signedFredholmDifference_eq]
  rw [dyadicLaw_tendsto_iff_contour _ R hR]
  apply forall_congr'
  intro ξ
  have hmodel := canonical_tendsto ξ R hR
  exact ⟨fun h => by simpa only [sub_self] using h.sub hmodel,
    fun h => by simpa only [sub_add_cancel,zero_add] using h.add hmodel⟩

/-- Exact comparison with both truncation remainders. -/
theorem signed_remainder (T : ℝ) {R : ℝ}
    (hr : 0 ≤ R) (ξ : ℝ) :
    spectrum T ξ - charFun (sineFirstGapLaw : Measure ℝ) ξ -
      signedFredholmDifference T ξ R = (spectrum T ξ - contourIntegral T ξ R) -
        ∫ y in Ioi R, phase ξ y - phase ξ R ∂sineFirstGapLaw := by
  rw [← canonical_remainder ξ hr,signedFredholmDifference_eq]
  ring

theorem signed_error {T R : ℝ} (ht : 1 < T) (hn : 0 < Ncount T (2 * T))
    (hr : 1 ≤ R) (ξ : ℝ) :
    ‖spectrum T ξ - charFun (sineFirstGapLaw : Measure ℝ) ξ -
      signedFredholmDifference T ξ R‖ ≤ 2 * meanGap T / R + 2 * Real.exp (1-R) := by
  rw [signed_remainder T (zero_le_one.trans hr),← canonical_remainder ξ
    (zero_le_one.trans hr)]
  exact (norm_sub_le _ _).trans (add_le_add
    (contourIntegral_error ht (zero_lt_one.trans_le hr) hn ξ) (canonical_exponential ξ hr))

/--
info: 'RiemannResearch.Analysis.HarmonicGap.signed_remainder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_remainder

/--
info: 'RiemannResearch.Analysis.HarmonicGap.signed_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_error

/--
info: 'RiemannResearch.Analysis.HarmonicGap.canonical_clipped'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms canonical_clipped

/--
info: 'RiemannResearch.Analysis.HarmonicGap.canonical_remainder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms canonical_remainder

/--
info: 'RiemannResearch.Analysis.HarmonicGap.canonical_error'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms canonical_error

/--
info: 'RiemannResearch.Analysis.HarmonicGap.canonical_exponential'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms canonical_exponential

/--
info: 'RiemannResearch.Analysis.HarmonicGap.canonical_iff_signed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms canonical_iff_signed

end RiemannResearch.Analysis.HarmonicGap
