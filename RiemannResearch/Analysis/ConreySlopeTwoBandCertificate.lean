/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ConreyInclusiveSlopeTwoWindow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Numerical specialization of the fixed-strike slope-two window

ConreyUnitSlopeTwoMicroscopicWindow.md uses the single strike 0.6665889.
All analytic input enters through the fixed-strike hypothesis of Conrey.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem exp_lower_power (n m : ℕ) {t q : ℝ} (ht : |t| ≤ 1)
    (hm : 0 < m) (hq : 0 ≤ q)
    (hlo : q ≤ (∑ i ∈ Finset.range m, t ^ i / i.factorial) -
      |t| ^ m * ((m + 1 : ℕ) / ((m.factorial : ℝ) * m))) :
    q ^ n ≤ Real.exp ((n : ℝ) * t) := by
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ hq
  have h := (abs_le.mp (Real.exp_bound ht hm)).1
  linarith only [hlo, h]

private theorem fixedBand_profile_lt :
    conreyStopLossProfile 0.6665889 < 0.49756312012 := by
  let v : ℝ := 0.6665889
  have hz : Real.exp (-(8 / 7) * v) ≤ 0.466817968811 := by
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num [v] : 0 ≤ (8 / 7) * v) 18)
    norm_num [v, Finset.sum_range_succ, Nat.factorial_succ]
  have hy : 0.12307102075 ≤ Real.exp (-(22 / 7) * v) := by
    let t : ℝ := -(22 / 7) * v / 3
    have h := exp_lower_power 3 18 (t := t) (q := 0.497414682987)
      (by norm_num [t,v]) (by decide) (by norm_num)
      (by norm_num [t,v, Finset.sum_range_succ, Nat.factorial_succ])
    norm_num [t, v] at h ⊢
    linarith only [h]
  have he : 1.6447084263 ≤ Real.exp 0.49756312012 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.49756312012) 16)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hb : Real.exp (-(22 / 7) * v) < 1 := Real.exp_lt_one_iff.mpr (by norm_num [v])
  have hd : 0 < 1 - Real.exp (-(8 / 7) * v) := by linarith only [hz]
  change conreyStopLossProfile v < _
  rw [conreyStopLossProfile, if_neg (by norm_num [v] : v ≠ 0)]
  apply (Real.log_lt_iff_lt_exp (div_pos (sub_pos.mpr hb) hd)).mpr
  apply (div_lt_iff₀ hd).mpr
  have hp := mul_le_mul he (sub_le_sub_left hz 1)
    (by norm_num : (0:ℝ) ≤ 1 - 0.466817968811) (Real.exp_pos _).le
  linarith only [hp, hy]

/-- For positive microscopic y this bounds the inclusive, one-sided count.
The zero endpoint is covered separately by the imported finite-window theorem. -/
theorem ConreyStopLossHypothesis.eventually_unit_slopeTwo_155584168
    (hF : ConreyStopLossHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ y ∈ Icc (0 : ℝ) 1.55584168,
      rightInclusiveCount T (1 / 2 + y / Real.log T) ≤
        T * Real.log T * Real.exp (-(2 * y)) := by
  apply hF.eventually_unit_slopeTwo (v := 0.6665889) (Y := 7 / 6)
    (by norm_num) (by norm_num) (by norm_num)
  · have h := exp_lower_power 3 16 (t := -(7/9)) (q := 0.45)
      (by norm_num) (by decide) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
    have he : 0.09 ≤ Real.exp (-(2 * (7 / 6))) := by
      norm_num at h ⊢
      linarith only [h]
    have hp : 1 / (2 * Real.pi) < 1 / 6 := by
      apply (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      linarith only [Real.pi_gt_three]
    linarith only [hp, he]
  · have he : 0.044525939032 ≤ Real.exp (-(2 * 1.55584168)) := by
      let t : ℝ := -(2 * 1.55584168) / 4
      have h := exp_lower_power 4 18 (t := t) (q := 0.459360102257)
        (by norm_num [t]) (by decide) (by norm_num)
        (by norm_num [t, Finset.sum_range_succ, Nat.factorial_succ])
      norm_num [t] at h ⊢
      linarith only [h]
    apply fixedBand_profile_lt.trans
    calc
      (0.49756312012 : ℝ) < 4 * 3.14159265358979323846 *
          ((1.55584168 - 0.6665889) * 0.044525939032) := by norm_num
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num))
        (mul_le_mul_of_nonneg_left he (by norm_num)) (by norm_num) (by positivity)

end RiemannResearch.Analysis.ActualZeroOrdinate
