/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotLambertL1
import RiemannResearch.Analysis.ConreyBaluyotLargeModuli
import RiemannResearch.Analysis.ConreyBaluyotProductTail
import RiemannResearch.Analysis.ConreyBaluyotMovingMain

/-!
# The full first admissible depth at the actual cutoff

At k = 2 the scale satisfies y² = T exactly. The two factors of
inverse zeta in the Mellin mass outweigh the one zeta from summing
the shift. This bounds all moduli, including the incomplete progressions.
No change of the mollifier length is needed.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open ActualZeroOrdinate

theorem moving_weight_half {T : ℝ} (ht : 1 < T) {k : ℕ} (hk : 2 ≤ k)
    (hy : 36 ≤ movingScale T k) :
    1 / 2 ≤ (weight (movingSigma T k) (movingScale T k)).re := by
  have hl := Real.log_pos ht
  have hk0 : 0 < k := by omega
  have hσ : 1 / 2 < movingSigma T k := lt_add_of_pos_right _ (by positivity :
    0 < (k : ℝ) / Real.log T)
  have hy1 : 1 < movingScale T k := by linarith
  have hu := (movingScale_calibration ht hk).2.1
  have hd : 2 * movingSigma T k - 1 = 2 * ((k : ℝ) / Real.log T) := by
    unfold movingSigma
    ring
  exact (one_half_lt_weight_re_at_real_strike hσ hy (by
    rw [hd, mul_assoc]
    linarith only [(div_le_iff₀ (Real.log_pos hy1)).mp hu])).le

theorem moving_exponential_power {T : ℝ} (ht : 1 < T) (k : ℕ) :
    T ^ (-(2 * movingSigma T k)) * T = Real.exp (-2 * (k : ℝ)) := by
  have ht0 := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  rw [show T ^ (-(2 * movingSigma T k)) * T = T ^ (1 - 2 * movingSigma T k) by
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_one, mul_comm], Real.rpow_def_of_pos ht0]
  congr 1
  unfold movingSigma
  field_simp
  ring

theorem movingScale_two_sq {T : ℝ} (ht : 0 < T) : movingScale T 2 ^ 2 = T := by
  unfold movingScale
  rw [sq, ← Real.exp_add]
  push_cast
  rw [show Real.log T - Real.log T / 2 + (Real.log T - Real.log T / 2) =
    Real.log T by ring, Real.exp_log ht]

private theorem first_depth_grid :
    ∀ᶠ T : ℝ in atTop, ((2 : ℕ) : ℝ) ≤ 1 * Real.log (Real.log T) := by
  simpa only [one_mul, Function.comp_def] using
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop ((2 : ℕ) : ℝ)

theorem movingResidueRows_two :
    ∀ᶠ T : ℝ in atTop, |movingResidueRows T 2| ≤
      24576 * Real.exp (-4) / Real.log T := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), first_depth_grid, movingSharp_lengths zero_lt_one,
    movingLength_bounds zero_lt_one] with T ht hb hl hy
  obtain ⟨hs, hs1, _, hy0, _, _, _⟩ := hl 2 le_rfl hb
  have ht0 := zero_lt_one.trans ht
  have hw := moving_weight_half ht le_rfl (hy 2 le_rfl hb).1
  unfold movingResidueRows
  dsimp only
  apply (residueRows_l1 ht0 hs hs1.le hy0 hw _ _ _).trans_eq
  rw [movingScale_two_sq ht0, mul_assoc 6144, moving_exponential_power ht]
  unfold movingSigma
  push_cast
  rw [show (-2 : ℝ) * 2 = -4 by norm_num]
  ring

theorem shiftDifferences_two :
    ∀ᶠ T : ℝ in atTop, shiftDifferences T 2 ≤
      (163 * (8 * Real.exp 2 + 8) + 35) * Real.exp (-4) := by
  filter_upwards [first_depth_grid, movingResidueRows_two,
    shiftDifferences_le_residueRows zero_lt_one,
    Real.tendsto_log_atTop.eventually_ge_atTop 24576] with T hb hr hd hl
  have h := hd 2 le_rfl hb
  norm_num at h
  have he : |movingResidueRows T 2| ≤ Real.exp (-4) := by
    apply hr.trans
    rw [div_le_iff₀ (by linarith : 0 < Real.log T)]
    linarith only [mul_le_mul_of_nonneg_right hl (Real.exp_pos (-4)).le]
  linarith only [h, (abs_le.mp he).2]

theorem movingTailEnergy_two :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, movingTailEnergy T 2 ≤ C * T * Real.exp (-4) := by
  refine ⟨512 * Real.pi * (163 * (8 * Real.exp 2 + 8) + 35) +
    (256 * Real.pi * 11844 * (4 * Real.exp 2 + 4) + 2704), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), first_depth_grid, shiftDifferences_two,
    movingTailEnergy_le_differences zero_lt_one] with T ht hb hd he
  have h := he 2 le_rfl hb
  norm_num at h
  linarith only [h, mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 512 * Real.pi * T)]

theorem movingEnergy_two :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, movingEnergy T 2 ≤ C * T * Real.exp (-4) := by
  obtain ⟨K, hK, hh⟩ := moving_tail_comparison zero_lt_one
  obtain ⟨A, hA, ha⟩ := movingTailEnergy_two
  refine ⟨2 * A + K, by positivity, ?_⟩
  filter_upwards [first_depth_grid, hh, ha] with T hb ht he
  have h := (ht 2 le_rfl hb).1
  norm_num at h
  linarith only [h, he]

end RiemannResearch.Analysis.ConreyBaluyot
