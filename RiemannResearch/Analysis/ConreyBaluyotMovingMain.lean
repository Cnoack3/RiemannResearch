/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotLambertMain
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff
import RiemannResearch.Analysis.ConreyBaluyotLambertNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform first-pole estimate on the moving grid

The large factor ζ(2σ) is included in the estimate. The cutoff error
in the dimensionless factor is at most 8 / T². The Mellin normalization
cost is at most 8 exp(2) exp(-2k). These estimates apply at every fixed
moving width B and every sufficiently large real upper height.
Source: the moving-energy handoff and the Lambert and Selberg identities
in the imported modules.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def movingSigma (T : ℝ) (k : ℕ) : ℝ := 1 / 2 + (k : ℝ) / Real.log T

def movingFirstPole (T : ℝ) (k : ℕ) : ℝ :=
  T / 2 * firstPoleFactor (movingSigma T k) (movingScale T k) (movingLength T k)

private theorem eventually_sqrt_large :
    ∀ᶠ T : ℝ in atTop, 11 * Real.log T ≤ T ^ (1 / 2 : ℝ) := by
  have hlim : Tendsto (fun T : ℝ => Real.log T * (1 / 2) ^ (1 : ℕ) *
      Real.exp (-(Real.log T * (1 / 2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Real.tendsto_log_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1/22)] with T ht h
  rw [Real.rpow_def_of_pos (zero_lt_one.trans ht)]
  rw [pow_one,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at h
  linarith only [h]

theorem movingLength_bounds {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      36 ≤ movingScale T k ∧ 1 ≤ movingLength T k ∧
      10 * movingScale T k * Real.log T ≤ (movingLength T k : ℝ) ∧
      (movingLength T k : ℝ) ≤ T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 4,
    eventually_sqrt_large, eventually_movingClip_short hB 0] with T ht hl hs hcap
  intro k hk hb
  let y := movingScale T k
  have hyl : 11 * Real.log T ≤ y := hs.trans (movingScale_calibration ht hk).1
  have hy : 36 ≤ y := by linarith only [hl,hyl]
  have hy0 : 0 < y := by linarith only [hy]
  have hlow : 10 * y * Real.log T ≤ (movingLength T k : ℝ) := by
    unfold movingLength
    rw [Nat.cast_min]
    apply le_min _ (Nat.le_ceil _)
    change 10 * y * Real.log T ≤ (⌊y ^ (1 + (1 : ℝ))⌋₊ : ℝ)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    have h := Nat.lt_floor_add_one (y ^ 2)
    linarith only [h,mul_le_mul_of_nonneg_left hyl hy0.le,hy,
      mul_le_mul_of_nonneg_left hl hy0.le]
  have hone : (1 : ℝ) ≤ movingLength T k := by
    apply le_trans _ hlow
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hy]) (by linarith only [hl])
  have hh := hcap k hk hb
  rw [Real.rpow_zero,mul_one] at hh
  exact ⟨hy,by exact_mod_cast hone,hlow,le_trans (Nat.cast_le.mpr (min_le_right _ _)) hh⟩

private theorem scale_normalization {T y : ℝ} (ht : 1 < T) {k : ℕ}
    (hk : 2 ≤ k) (hu : 1 / Real.log y ≤ (k : ℝ) / Real.log T)
    (hy : 36 ≤ y) (hcap : (k : ℝ) / Real.log T ≤ 1 / 4) :
    1 / 2 ≤ (weight (movingSigma T k) y).re ∧
    1 / (weight (movingSigma T k) y).re ≤
      1 + 8 * y ^ (-2 * ((k : ℝ) / Real.log T)) := by
  let σ := movingSigma T k
  let w := (weight σ y).re
  have hl := Real.log_pos ht
  have hy1 : 1 < y := by linarith only [hy]
  have hd : 2 * σ - 1 = 2 * ((k : ℝ) / Real.log T) := by unfold σ movingSigma; ring
  have hk0 : 0 < k := by omega
  have hσ : 1 / 2 < σ := lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have hw : 1 / 2 ≤ w := (one_half_lt_weight_re_at_real_strike hσ hy (by
    rw [hd,mul_assoc]
    linarith only [(div_le_iff₀ (Real.log_pos hy1)).mp hu])).le
  have hp : 0 < w := by linarith only [hw]
  have ha := weight_re_transition_approx hσ (by linarith only [hd,hcap]) hy1.le
  rw [hd,← neg_mul] at ha
  have hy0 : 0 < y := by linarith only [hy]
  have hr := mul_le_mul_of_nonneg_right hcap
    (show 0 ≤ y ^ (-2 * ((k : ℝ) / Real.log T)) by positivity)
  have hlow : 1 - w ≤ 4 * y ^ (-2 * ((k : ℝ) / Real.log T)) := by
    unfold w
    linarith only [(abs_le.mp ha).1,hr]
  refine ⟨hw,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [hlow,mul_le_mul_of_nonneg_right hw
    (show 0 ≤ y ^ (-2 * ((k : ℝ) / Real.log T)) by positivity)]

private theorem moving_lambert_error {T : ℝ} (ht : 1 < T) {k : ℕ} (hk : 2 ≤ k)
    {N : ℕ} (hN : (N : ℝ) ≤ T) {y : ℝ} (hy : 0 < y)
    (hlo : 10 * y * Real.log T ≤ (N : ℝ)) :
    8 * (N : ℝ) ^ 2 * poleZeta (movingSigma T k) * Real.exp (-((N : ℝ) / (2 * y))) ≤
      8 / T ^ 2 := by
  have hl := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < k := by omega
  have hσ : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have hz : poleZeta (movingSigma T k) ≤ T := by
    apply (weightZeta_power_bounds hσ).2.trans
    have hd : 2 * movingSigma T k - 1 = 2 * (k : ℝ) / Real.log T := by
      unfold movingSigma; ring
    rw [hd,one_div_div]
    have h := div_le_self hl.le (by linarith only [hk'] : 1 ≤ 2 * (k : ℝ))
    linarith only [h, Real.log_le_sub_one_of_pos ht0]
  have he : Real.exp (-((N : ℝ) / (2 * y))) ≤ (T ^ 5)⁻¹ := by
    have h : (5 : ℕ) * Real.log T ≤ (N : ℝ) / (2 * y) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * y)).mpr
      push_cast
      linarith only [hlo]
    apply (Real.exp_le_exp.mpr (neg_le_neg h)).trans_eq
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log ht0]
  calc
    _ ≤ 8 * T ^ 2 * T * (T ^ 5)⁻¹ := by
      have := poleZeta_pos hσ
      gcongr
    _ = _ := by field_simp

/-- First-pole bound for every admissible scale, including intermediate
lengths between the integer rows. -/
theorem firstPole_at_scale {T y : ℝ} (ht : 1 < T) {k N : ℕ} (hk : 2 ≤ k)
    (hy : 36 ≤ y) (hu : 1 / Real.log y ≤ (k : ℝ) / Real.log T)
    (hq : (k : ℝ) / Real.log T ≤ 1 / 4) (hN : (N : ℝ) ≤ T)
    (hlo : 10 * y * Real.log T ≤ (N : ℝ)) :
    1 / 2 ≤ (weight (movingSigma T k) y).re ∧
    firstPoleFactor (movingSigma T k) y N - 1 ≤
      8 * y ^ (-2 * ((k : ℝ) / Real.log T)) + 8 * Real.exp (-2 * (k : ℝ)) := by
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hy0 : 0 < y := by linarith only [hy]
  have hk0 : 0 < k := by omega
  have hσ : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  obtain ⟨hw,hn⟩ := scale_normalization ht hk hu hy hq
  have herr := moving_lambert_error ht hk hN hy0 hlo
  have he : 8 / T ^ 2 ≤ 8 * Real.exp (-2 * (k : ℝ)) := by
    have hh : (k : ℝ) ≤ Real.log T := by linarith only [(div_le_iff₀ hl).mp hq, hl]
    rw [div_eq_mul_inv,← Real.exp_log ht0,← Real.exp_nat_mul,← Real.exp_neg]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [hh]
  have h := (firstPoleFactor_le hσ hy0 hw N).trans
    (add_le_add hn (herr.trans he))
  exact ⟨hw, by linarith only [h]⟩

/-- At strike k every shorter scale indexed by 2 ≤ j ≤ k is admissible.
The first error retains its exact dependence on the scale. -/
theorem grid_firstPole_bound {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k j : ℕ, 2 ≤ j → j ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      1 / 2 ≤ (weight (movingSigma T k) (movingScale T j)).re ∧
      firstPoleFactor (movingSigma T k) (movingScale T j) (movingLength T j) - 1 ≤
        8 * movingScale T j ^ (-2 * ((k : ℝ) / Real.log T)) + 8 * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), movingLength_bounds hB,
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
      with T ht hlen hcap
  intro k j hj hjk hb
  have hk := hj.trans hjk
  have hjb := ((Nat.cast_le (α := ℝ)).mpr hjk).trans hb
  have hl := Real.log_pos ht
  rw [← mul_div_assoc] at hcap
  have hq := (div_le_div_of_nonneg_right hb hl.le).trans hcap
  obtain ⟨hy,_,hlo,hN⟩ := hlen j hj hjb
  have hu := (movingScale_calibration ht hj).2.1.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hl.le)
  exact firstPole_at_scale ht hk hy hu hq hN hlo

theorem moving_firstPole_bound {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingFirstPole T k - T / 2 ≤ (4 * Real.exp 2 + 4) * T * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), grid_firstPole_bound hB] with T ht h
  intro k hk hb
  have hh := (h k k hk le_rfl hb).2
  rw [(movingScale_calibration ht hk).2.2] at hh
  unfold movingFirstPole
  linarith only [mul_le_mul_of_nonneg_left hh (zero_lt_one.trans ht).le]

end RiemannResearch.Analysis.ConreyBaluyot
