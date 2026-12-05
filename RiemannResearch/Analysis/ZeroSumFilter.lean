/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PositiveGapFourierTruncation
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.SampledHorizontalArgument

/-! # An upper estimate on the squared zero sum sufficient for the prime trace

Write Y_T(r) for the actual second moment of the count in a width-r window,
and Y(r) for its sine prediction. The filtered power of the finite zero sum
equals 8 Y_T(r) − Y_T(2r). Its Fourier multiplier is nonnegative.

The only open arithmetic estimate in the sufficient direction is
`ZeroSumFilterUpper`, the eventual upper bound 8 Y(r) − Y(2r) + ε on this
power at each fixed positive rational width. The doubling bound for the
finite second moment gives initial quadratic growth of the upper error.
The self-pairs and cubic sine gap bound give a quartic lower error.
Iteration towards larger and smaller widths contracts both errors by 1/2.
These bounds require no assertion about collisions, RH, GUE or smooth
window variance. All sums count analytic copies of all positive zeros
through height T. The frequency integrals are over the entire real line.

Sources for the finite identities are `PositiveGapFourierTruncation` and
`MontgomeryWindowPairCorrelation`. For the pair-count convention see
Goldston, Lee, Schettler and Suriajaya, https://arxiv.org/abs/2503.15449.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace

open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap
open PositiveGapFourierTruncation MarkedFourierTail TentFourierInversion
open GaussianSpectralWindows (amplitude amplitude_norm_le)

/-- The square of the modulus of the sum of T^(iαγ) over all occurrences. -/
def projectedZeroPower (T α : ℝ) : ℝ :=
  ‖amplitude Finset.univ (ordinateFrequency T) 0 α‖ ^ 2

/-- Nonnegative multiplier of the full zero power spectrum. -/
def zeroSumFilter (r α : ℝ) : ℝ := 8 * tentTransform r α - tentTransform (2*r) α

def zeroSumFilterEnergy (T r : ℝ) : ℝ :=
  (∫ α : ℝ, zeroSumFilter r α * projectedZeroPower T α) / (T * Real.log T / (2 * Real.pi))

theorem zeroSumFilter_eq (r α : ℝ) :
    zeroSumFilter r α = 4 * tentTransform r α * (1 + Real.sin (Real.pi * r * α)^2) := by
  have he : tentTransform (2*r) α = 4 * tentTransform r α * Real.cos (Real.pi*r*α)^2 := by
    by_cases h : α = 0
    · simp [tentTransform, h] <;> ring
    · simp only [tentTransform, if_neg h, show Real.pi * (2*r) * α = 2*(Real.pi*r*α) by ring,
        Real.sin_two_mul]
      ring
  have hc : Real.cos (Real.pi*r*α)^2 = 1 - Real.sin (Real.pi*r*α)^2 := by
    linarith only [Real.sin_sq_add_cos_sq (Real.pi*r*α)]
  rw [zeroSumFilter, he, hc]
  ring

theorem four_mul_tentTransform_le_zeroSumFilter (r α : ℝ) :
    4 * tentTransform r α ≤ zeroSumFilter r α := by
  rw [zeroSumFilter_eq]
  nlinarith only [mul_nonneg (tentTransform_nonneg r α) (sq_nonneg (Real.sin (Real.pi*r*α)))]

theorem zeroSumFilter_nonneg (r α : ℝ) : 0 ≤ zeroSumFilter r α :=
  (mul_nonneg (by norm_num) (tentTransform_nonneg r α)).trans
    (four_mul_tentTransform_le_zeroSumFilter r α)

theorem zeroPower_integrable (T r : ℝ) :
    Integrable (fun α => tentTransform r α * projectedZeroPower T α) := by
  have hH : Integrable (tentTransform r) := (tentTransform_integrable_complex r).re
  apply (hH.mul_const (((Finset.univ : Finset (Copies T)).card : ℝ)^2)).mono'
  · have hc : Continuous (projectedZeroPower T) := by
      unfold projectedZeroPower amplitude GaussianSpectralWindows.phase
      fun_prop
    exact ((tentTransform_measurable r).mul hc.measurable).aestronglyMeasurable
  · filter_upwards with α
    unfold projectedZeroPower
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tentTransform_nonneg _ _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (amplitude_norm_le _ _ _ _) 2) (tentTransform_nonneg _ _)

private theorem zeroPower_triangle {T r : ℝ} (hT : 1 < T) (hr : 0 ≤ r) :
    (∫ α : ℝ, tentTransform r α * projectedZeroPower T α) / (T * Real.log T / (2 * Real.pi)) =
      unfoldedWindowEnergy T r := full_power_physical hT hr

theorem zeroSumFilterEnergy_eq {T r : ℝ} (hT : 1 < T) (hr : 0 ≤ r) :
    zeroSumFilterEnergy T r = 8 * unfoldedWindowEnergy T r - unfoldedWindowEnergy T (2*r) := by
  unfold zeroSumFilterEnergy zeroSumFilter
  simp only [sub_mul, mul_assoc]
  rw [integral_sub ((zeroPower_integrable T r).const_mul 8) (zeroPower_integrable T (2*r)),
    integral_const_mul, sub_div, mul_div_assoc, zeroPower_triangle hT hr,
    zeroPower_triangle hT (show 0 ≤ 2*r by positivity)]

/-- The finite doubling bound follows pointwise on the Fourier side. -/
theorem unfoldedWindowEnergy_double_le {T r : ℝ} (hT : 1 < T) (hr : 0 ≤ r) :
    unfoldedWindowEnergy T (2*r) ≤ 4 * unfoldedWindowEnergy T r := by
  have hm : (∫ α : ℝ, tentTransform (2*r) α * projectedZeroPower T α) ≤
      ∫ α : ℝ, 4 * (tentTransform r α * projectedZeroPower T α) := by
    apply integral_mono (zeroPower_integrable T (2*r)) ((zeroPower_integrable T r).const_mul 4)
    intro α
    have h := four_mul_tentTransform_le_zeroSumFilter r α
    unfold zeroSumFilter at h
    have he : tentTransform (2*r) α ≤ 4 * tentTransform r α := by linarith only [h]
    exact (mul_le_mul_of_nonneg_right he (show 0 ≤ projectedZeroPower T α from sq_nonneg _)).trans_eq
      (mul_assoc _ _ _)
  rw [integral_const_mul] at hm
  rw [← zeroPower_triangle hT (show 0 ≤ 2*r by positivity), ← zeroPower_triangle hT hr,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hm
    (div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity))

/-- The sole open upper estimate on the filtered actual zero sum. -/
def ZeroSumFilterUpper : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, zeroSumFilterEnergy T q ≤
      8 * sineWindowEnergy q - sineWindowEnergy (2*(q : ℝ)) + ε

private def zeroWindowError (T r : ℝ) := unfoldedWindowEnergy T r - sineWindowEnergy r

private theorem filterUpper_step (h : ZeroSumFilterUpper) {q : ℚ} (hq : 0 < q) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 8 * zeroWindowError T q ≤ zeroWindowError T (2*(q : ℝ)) + ε := by
  have hr : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
  filter_upwards [h q hq ε hε, eventually_gt_atTop (1 : ℝ)] with T hf hT
  rw [zeroSumFilterEnergy_eq hT hr] at hf
  unfold zeroWindowError
  linarith only [hf]

private theorem sineWindow_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ sineWindowEnergy r ∧ sineWindowEnergy r ≤ r + 2 * r^2 ∧
      sineWindowEnergy r ≤ r + (2 * Real.pi^2 / 9) * r^4 := by
  have hz : sineGapMass 0 = 0 := by simp [sineGapMass]
  have hn := intervalIntegral.integral_nonneg (μ := volume) hr
    (fun u hu => (hz ▸ sineGapMass_mono hu.1 : 0 ≤ sineGapMass u))
  have hm := intervalIntegral.integral_mono_on (μ := volume) hr
    sineGapMass_mono.intervalIntegrable (g := fun _ : ℝ => sineGapMass r)
    intervalIntegrable_const (fun u hu => sineGapMass_mono hu.2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  have hlin := (sineGapMass_increment_bounds hr).2
  rw [hz, sub_zero, sub_zero] at hlin
  have hq := mul_le_mul_of_nonneg_left hlin hr
  have hc := mul_le_mul_of_nonneg_left (sineGapMass_le_cubic hr) hr
  unfold sineWindowEnergy
  exact ⟨by linarith only [hr, hn], by nlinarith only [hm, hq], by nlinarith only [hm, hc]⟩

private theorem selfPairs_le_window {T r : ℝ} (hT : 1 < T) (hr : 0 ≤ r) :
    r * ((Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi))) ≤ unfoldedWindowEnergy T r := by
  have hn : Ncount 0 T ≤ actualCollision T := by rw [actualCollision_eq_count_add_excess]; omega
  have hD : 0 ≤ T * Real.log T / (2 * Real.pi) :=
    div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity)
  have hm : r * ((Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi))) ≤
      r * ((actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hn) hD) hr
  have hi := intervalIntegral.integral_nonneg (μ := volume) hr (fun u _ => positiveGapMass_nonneg hT u)
  rw [unfoldedWindowEnergy, physicalTriangle_eq_collision_add_positive_gaps hT hr]
  linarith only [hm, hi]

private theorem filterUpper_upper (h : ZeroSumFilterUpper) (n : ℕ) :
    ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, zeroWindowError T q ≤
        (1/2 : ℝ)^n * ((q : ℝ) + 2 * (q : ℝ)^2) + ε := by
  induction n with
  | zero =>
    intro q hq ε he
    have hr : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
    filter_upwards [filterUpper_step h hq he, eventually_gt_atTop (1 : ℝ)] with T hf hT
    unfold zeroWindowError at hf ⊢
    simp only [pow_zero, one_mul]
    linarith only [hf, unfoldedWindowEnergy_double_le hT hr, (sineWindow_bounds hr).2.1,
      (sineWindow_bounds (show (0:ℝ) ≤ 2*q by positivity)).1, he]
  | succ n ih =>
    intro q hq ε he
    have hr : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
    have hx := ih (2*q) (by positivity) ε he
    push_cast at hx
    filter_upwards [filterUpper_step h hq he, hx] with T hf hnext
    rw [pow_succ]
    nlinarith only [hf, hnext, he, mul_nonneg (show 0 ≤ (1/2:ℝ)^n by positivity) hr]

private theorem filterUpper_lower (h : ZeroSumFilterUpper) (n : ℕ) :
    ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, -((1/2 : ℝ)^n * (2 * Real.pi^2 / 9 * (q : ℝ)^4)) - ε ≤
        zeroWindowError T q := by
  induction n with
  | zero =>
    intro q hq ε he
    have hr : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
    have hn : Tendsto (fun T : ℝ => (q : ℝ) * ((Ncount 0 T : ℝ) / (T*Real.log T/(2*Real.pi))))
        atTop (𝓝 (q:ℝ)) := by
      simpa only [mul_one] using tendsto_count_div_mainTerm.const_mul (q:ℝ)
    filter_upwards [hn.eventually_const_lt (sub_lt_self _ he), eventually_gt_atTop (1 : ℝ)] with T ht hT
    simp only [zeroWindowError, pow_zero, one_mul]
    linarith only [ht, selfPairs_le_window hT hr, (sineWindow_bounds hr).2.2]
  | succ n ih =>
    intro q hq ε he
    have hq' : 0 < q/2 := by positivity
    have hf := filterUpper_step h hq' (half_pos he)
    have hx := ih (q/2) hq' (ε/16) (by positivity)
    push_cast at hf hx
    filter_upwards [hf, hx] with T hstep hprev
    rw [show 2*((q:ℝ)/2) = (q:ℝ) by ring] at hstep
    rw [pow_succ]
    nlinarith only [hstep, hprev]

private theorem exists_halfPow_mul_lt (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, (1/2 : ℝ)^n * C < ε := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  have hl : Tendsto (fun n : ℕ => (1/2 : ℝ)^n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp.mul_const C
  exact (hl.eventually_lt_const he).exists

theorem sineWindowMoment_of_zeroSumFilterUpper (h : ZeroSumFilterUpper) : SineWindowMoment := by
  apply sineWindowMoment_of_rational
  intro q hq
  apply tendsto_sub_nhds_zero_iff.mp
  change Tendsto (fun T => zeroWindowError T q) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' := half_pos he
  obtain ⟨n, hn⟩ := exists_halfPow_mul_lt ((q : ℝ) + 2 * (q : ℝ)^2) he'
  obtain ⟨m, hm⟩ := exists_halfPow_mul_lt (2 * Real.pi^2 / 9 * (q : ℝ)^4) he'
  filter_upwards [filterUpper_upper h n q hq _ he', filterUpper_lower h m q hq _ he'] with T hu hl
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith only [hm, hl], by linarith only [hn, hu]⟩

theorem zeroSumFilterUpper_iff_sineWindowMoment : ZeroSumFilterUpper ↔ SineWindowMoment := by
  refine ⟨sineWindowMoment_of_zeroSumFilterUpper, ?_⟩
  intro h q hq ε he
  have hr : (0 : ℝ) < q := by exact_mod_cast hq
  have hh := ((h _ hr).const_mul 8).sub (h (2*(q:ℝ)) (by positivity))
  filter_upwards [hh.eventually_lt_const (lt_add_of_pos_right _ he),
    eventually_gt_atTop (1 : ℝ)] with T hf hT
  rw [zeroSumFilterEnergy_eq hT hr.le]
  exact hf.le

theorem sampledPrimeTrace_of_zeroSumFilterUpper (h : ZeroSumFilterUpper)
    (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => sampledHorizontalArgument T q) atTop (𝓝 (sineGapMass q - q)) := by
  have hp := positiveGapPCC_of_sineWindowMoment (sineWindowMoment_of_zeroSumFilterUpper h)
  have ht := positiveGapPCC_iff_primeProbeTrace.mp hp q hq
  exact ⟨ht, (sampledPrimeTrace_tendsto_zero_iff_horizontal (by exact_mod_cast hq.le)).mp ht⟩

end RiemannResearch.Analysis.MontgomeryPrimeTrace
