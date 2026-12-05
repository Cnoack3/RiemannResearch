/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroSumFilterBand
import RiemannResearch.Analysis.MontgomeryLocalMass

/-! # A quantitative estimate for the filtered ordinate power on finite bands

A tent of width 1/(πB) detects every frequency in the band of radius B.
Its integral against the squared projected zero sum is bounded by the
width-one window moment divided by πB. This gives a finite estimate
linear in B and quadratic in the target width, retaining all projected
ties at all heights. The argument avoids separation of the zeros.

The short-window second-moment estimate of Goldston, Lee, Schettler and
Suriajaya, https://arxiv.org/abs/2503.15449, Propositions 1 and 2, gives
a bounded unit-width moment unconditionally in the literature. In Lean
the application takes the corresponding moment bound as an input. This
proves the proposed sharp upper estimate for q sufficiently small in
terms of the band radius, even when B exceeds one. The all-width sharp
comparison remains open.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroWindowVariance MontgomeryPositiveGap
  PositiveGapFourierTruncation MarkedFourierTail TentFourierInversion

private theorem band_tent_sinc (q α : ℝ) :
    tentTransform q α = q^2 * Real.sinc (Real.pi*q*α)^2 := by
  by_cases hα : α = 0
  · simp [tentTransform, hα]
  by_cases hq : q = 0
  · simp [tentTransform, hq]
  have he : Real.pi*q*α ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hq) hα
  rw [tentTransform, if_neg hα, Real.sinc_of_ne_zero he]
  field_simp [Real.pi_ne_zero, hq, hα]

private theorem band_filter_le_sq (q α : ℝ) : zeroSumFilter q α ≤ 8*q^2 := by
  have hs : Real.sinc (Real.pi*q*α)^2 ≤ 1 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (Real.pi*q*α)) 2
    simpa only [sq_abs, one_pow] using he
  have hu := mul_le_mul_of_nonneg_left hs (sq_nonneg q)
  rw [zeroSumFilter, band_tent_sinc q α]
  linarith only [hu, tentTransform_nonneg (2*q) α]

private theorem band_filter_power_integrable (T q : ℝ) :
    Integrable (fun α => zeroSumFilter q α * projectedZeroPower T α) := by
  simp only [zeroSumFilter, sub_mul, mul_assoc]
  exact ((zeroPower_integrable T q).const_mul 8).sub (zeroPower_integrable T (2*q))

/-- Contracting a positive physical window contracts the overlap
triangle by at least the same linear factor. -/
theorem unfoldedWindowEnergy_contract_one {T r : ℝ} (hT : 1 < T) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    unfoldedWindowEnergy T r ≤ r * unfoldedWindowEnergy T 1 := by
  let L := Real.log T / (2 * Real.pi)
  have hterm (d : ℝ) (hd : 0 ≤ d) : max (r/L - d) 0 ≤ r * max (1/L - d) 0 := by
    apply max_le
    · have hs := mul_le_mul_of_nonneg_right hr1 hd
      have hm := mul_le_mul_of_nonneg_left (le_max_left (1/L-d) 0) hr
      rw [show r/L = r*(1/L) by ring]
      linarith only [hs, hm]
    · exact mul_nonneg hr (le_max_right _ _)
  unfold unfoldedWindowEnergy actualPhysicalTriangleEnergy
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (zero_lt_one.trans hT).le
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm _ (abs_nonneg _)

/-- Finite-height band estimate for the full projected zero power. -/
theorem zeroSumFilterBandEnergy_le_unit_moment {T B : ℝ}
    (hT : 1 < T) (hB : 1 ≤ B) (q : ℝ) :
    zeroSumFilterBandEnergy T q B ≤ 12 * Real.pi * B * q^2 * unfoldedWindowEnergy T 1 := by
  let r := (Real.pi * B)⁻¹
  let D := T * Real.log T / (2 * Real.pi)
  let W := {α : ℝ | B ≤ |α|}ᶜ
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hr : 0 < r := inv_pos.mpr (mul_pos Real.pi_pos hBp)
  have hr1 : r ≤ 1 := by
    have hp := mul_le_mul_of_nonneg_left hB Real.pi_pos.le
    exact inv_le_one_of_one_le₀ (by linarith only [hp, Real.pi_gt_three])
  have hD : 0 < D := div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  have hW : MeasurableSet W := (measurableSet_le measurable_const measurable_id.abs).compl
  let k := 12*q^2 / r^2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hdom (α : ℝ) (hα : α ∈ W) : zeroSumFilter q α ≤ k * tentTransform r α := by
    change ¬ B ≤ |α| at hα
    have hα' : |α| ≤ B := (lt_of_not_ge hα).le
    have hz : |Real.pi*r*α| ≤ 1 := by
      rw [show Real.pi*r*α = α/B by dsimp [r]; field_simp [Real.pi_ne_zero,hBp.ne'],
        abs_div, abs_of_pos hBp]
      exact (div_le_one hBp).mpr hα'
    have hs := GaussianGapTests.one_sub_sinc_sq_le (Real.pi*r*α)
    have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs, one_pow] at hz'
    have hs' : (2:ℝ)/3 ≤ Real.sinc (Real.pi*r*α)^2 := by linarith only [hz',hs]
    calc
      _ ≤ 8*q^2 := band_filter_le_sq q α
      _ ≤ 12*q^2 * Real.sinc (Real.pi*r*α)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg q)]
      _ = k * tentTransform r α := by
        rw [band_tent_sinc]; dsimp only [k]; field_simp [hr.ne']
  have hi := zeroPower_integrable T r
  have hfull : (∫ α in W, zeroSumFilter q α * projectedZeroPower T α) ≤
      k * (∫ α : ℝ, tentTransform r α * projectedZeroPower T α) := by
    rw [← integral_const_mul]
    apply le_trans _ (setIntegral_le_integral (s := W) (hi.const_mul k)
      (ae_of_all _ (fun α => mul_nonneg hk (mul_nonneg (tentTransform_nonneg _ _) (sq_nonneg _)))))
    apply setIntegral_mono_on (band_filter_power_integrable T q).integrableOn
      (hi.const_mul k).integrableOn hW
    intro α hα
    exact (mul_le_mul_of_nonneg_right (hdom α hα)
      (show 0 ≤ projectedZeroPower T α from sq_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hpower : (∫ α : ℝ, tentTransform r α * projectedZeroPower T α) / D =
      unfoldedWindowEnergy T r := full_power_physical hT hr.le
  calc
    _ ≤ k * (∫ α : ℝ, tentTransform r α * projectedZeroPower T α) / D :=
      div_le_div_of_nonneg_right hfull hD.le
    _ = k * unfoldedWindowEnergy T r := by rw [mul_div_assoc, hpower]
    _ ≤ k * (r * unfoldedWindowEnergy T 1) :=
      mul_le_mul_of_nonneg_left (unfoldedWindowEnergy_contract_one hT hr.le hr1) hk
    _ = _ := by dsimp [k, r]; field_simp [Real.pi_ne_zero, hBp.ne']

private theorem sine_filter_ge_linear {q : ℝ} (hq : 0 ≤ q) (hsmall : q ≤ 1 / 2) :
    4*q ≤ 8*sineWindowEnergy q - sineWindowEnergy (2*q) := by
  have hz : sineGapMass 0 = 0 := by simp [sineGapMass]
  have hl : q ≤ sineWindowEnergy q := by
    have hn := intervalIntegral.integral_nonneg (μ := volume) hq
      (fun u hu => (hz ▸ sineGapMass_mono hu.1 : 0 ≤ sineGapMass u))
    unfold sineWindowEnergy
    linarith only [hn]
  have hu : sineWindowEnergy (2*q) ≤ 2*q + (2*q)^2 := by
    rw [sineWindowEnergy_eq]
    have h : 0 ≤ ∫ s in (0:ℝ)..(2*q), (2*q-s) * Real.sinc (Real.pi*s)^2 :=
      intervalIntegral.integral_nonneg (by positivity)
        (fun _ hu => mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg _))
    linarith only [h]
  nlinarith only [hl,hu,mul_le_mul_of_nonneg_left hsmall hq]

/-- A range of sharp fixed-band upper comparisons in terms of the actual
unit-width moment. This estimate is finite and uses no zero-location premise. -/
theorem zeroSumFilterBandEnergy_le_model_of_small {T B q : ℝ}
    (hT : 1 < T) (hB : 1 ≤ B) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hsmall : 3 * Real.pi * B * q * unfoldedWindowEnergy T 1 ≤ 1) :
    zeroSumFilterBandEnergy T q B ≤ 8*sineWindowEnergy q - sineWindowEnergy (2*q) := by
  apply (zeroSumFilterBandEnergy_le_unit_moment hT hB q).trans
  apply le_trans _ (sine_filter_ge_linear hq hq')
  nlinarith only [mul_le_mul_of_nonneg_left hsmall hq]

/-- The published short-window estimate supplies a common height threshold
and a positive constant c for the sharp comparison on 0 ≤ Bq ≤ c, for all
real radii B ≥ 1. Its proof as an analytic zeta statement remains an input. -/
theorem eventual_zeroSumFilterBandEnergy_le_model_of_shortWindow
    (hW : ShortWindowSecondMomentUpper) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ B q : ℝ, 1 ≤ B → 0 ≤ q → B*q ≤ c →
      zeroSumFilterBandEnergy T q B ≤ 8*sineWindowEnergy q - sineWindowEnergy (2*q) := by
  obtain ⟨R, hR, hbb⟩ := hW 1 zero_lt_one
  let C := R^2 + R
  have hC : 0 < C := by dsimp [C]; nlinarith
  let K := 3 * Real.pi * C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min (1/2) (1/K), lt_min (by norm_num) (by positivity), ?_⟩
  filter_upwards [hbb, eventually_gt_atTop (1:ℝ)] with T hbbT hT
  change unfoldedWindowEnergy T R ≤ R^2 + 1*R at hbbT
  rw [one_mul] at hbbT
  have he : unfoldedWindowEnergy T 1 ≤ C := (unfoldedWindowEnergy_mono T hT hR).trans hbbT
  intro B q hB hq hs
  have hqle : q ≤ B*q := by linarith only [mul_le_mul_of_nonneg_right hB hq]
  apply zeroSumFilterBandEnergy_le_model_of_small hT hB hq
    (hqle.trans (hs.trans (min_le_left _ _)))
  have hbq := (le_div_iff₀ hK).mp (hs.trans (min_le_right _ _))
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  calc
    _ ≤ 3*Real.pi*B*q*C := mul_le_mul_of_nonneg_left he (by positivity)
    _ = B*q*K := by dsimp [K]; ring
    _ ≤ _ := hbq

open MontgomeryPoisson MontgomeryFormFactor MontgomeryLocalMass

private theorem physical_triangle_le_cauchy {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (x : ℝ) :
    max (r - |x|) 0 ≤ (2*r) * cauchyWeight x := by
  have hn := mul_nonneg (show 0 ≤ 2*r by positivity) (cauchyWeight_nonneg x)
  apply max_le _ hn
  by_cases hx : |x| ≤ 1
  · have hx' := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs, one_pow] at hx'
    have hh : 1/2 ≤ cauchyWeight x := by
      unfold cauchyWeight
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hx']
    nlinarith only [mul_le_mul_of_nonneg_left hh hr, abs_nonneg x]
  · exact (sub_nonpos.mpr (hr1.trans (le_of_not_ge hx))).trans hn

/-- An unconditional logarithmic estimate for the projected unit-width
triangle from the zero-count bound on physical unit intervals. -/
theorem eventual_unfoldedWindowEnergy_one_le_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T 1 ≤ C*Real.log T := by
  obtain ⟨C,hC,hbound⟩ := exists_formFactor_le_log
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (9:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (2*Real.pi)]
    with T hT hlog
  let r := 1 / (Real.log T / (2*Real.pi))
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hp : 0 < T := by linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    have hx : 1 ≤ Real.log T/(2*Real.pi) := (le_div_iff₀ (by positivity)).mpr (by simpa using hlog)
    exact div_le_self zero_le_one hx
  let x := copyOrdinate T
  let K := ∑ i : Copies T, ∑ j : Copies T, cauchyWeight (x i-x j)
  have hKs : (pairSum x 0).re = K := by
    have he : pairSum x 0 = (K : ℂ) := by simp [pairSum, K, ZeroOrdinate.phase]
    rw [he, Complex.ofReal_re]
  have hY : unfoldedWindowEnergy T 1 ≤ 2*r*K/T := by
    change (∑ i : Copies T, ∑ j : Copies T, max (r-|x i-x j|) 0)/T ≤ _
    apply div_le_div_of_nonneg_right _ hp.le
    simp only [K, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      physical_triangle_le_cauchy hr hr1 _
  calc
    _ ≤ 2*r*K/T := hY
    _ = 2*formFactor T 0 := by
      rw [formFactor, zero_mul, hKs]
      dsimp only [r]
      field_simp [hL.ne', hp.ne', Real.pi_ne_zero]
    _ ≤ _ := by linarith only [hbound T 0 hT]

/-- All fixed bands, including the part above frequency one, have
normalized filtered power of order at most log T unconditionally. -/
theorem eventual_zeroSumFilterBandEnergy_le_log (q B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, zeroSumFilterBandEnergy T q B ≤ C * Real.log T := by
  obtain ⟨C, hC, hbound⟩ := eventual_unfoldedWindowEnergy_one_le_log
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨12*Real.pi*B*q^2*C, by positivity, ?_⟩
  filter_upwards [hbound,eventually_gt_atTop (1:ℝ)] with T hb hT
  exact (zeroSumFilterBandEnergy_le_unit_moment hT hB q).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (mul_assoc _ _ _).symm)

/-- A shrinking range with the sharp upper comparison, at every radius.
The height threshold and constant are independent of both the width and
the frequency radius. The logarithmic loss is the only loss relative to
the published unit-width bound in this calculation. -/
theorem eventual_zeroSumFilterBandEnergy_le_model_log_range :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∀ B q : ℝ, 1 ≤ B → 0 ≤ q → B*q*Real.log T ≤ c →
      zeroSumFilterBandEnergy T q B ≤ 8*sineWindowEnergy q - sineWindowEnergy (2*q) := by
  obtain ⟨C, hC, hU⟩ := eventual_unfoldedWindowEnergy_one_le_log
  let K := 3 * Real.pi * (C+1)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min (1/2) (1/K), lt_min (by norm_num) (by positivity), ?_⟩
  filter_upwards [hU, eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hunit hT hL
  intro B q hB hq hs
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hqle : q ≤ B*q*Real.log T := by
    linarith only [mul_le_mul_of_nonneg_right hB hq,
      mul_le_mul_of_nonneg_left hL (mul_nonneg hB0 hq)]
  apply zeroSumFilterBandEnergy_le_model_of_small hT hB hq
    (hqle.trans (hs.trans (min_le_left _ _)))
  have hbq := (le_div_iff₀ hK).mp (hs.trans (min_le_right _ _))
  have hh : unfoldedWindowEnergy T 1 ≤ (C+1)*Real.log T := by linarith only [hunit,hL]
  calc
    _ ≤ 3*Real.pi*B*q*((C+1)*Real.log T) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = B*q*Real.log T*K := by dsimp [K]; ring
    _ ≤ _ := hbq

end RiemannResearch.Analysis.MontgomeryPrimeTrace
