/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFirstDepth

/-!
# Uniform energy and the cost of the centered rows

Use the actual clipped mollifier, with no change to the depth grid.  The first
identity separates the exact signed residue sum from its comparison error.
The latter has a uniform one-sided bound, so the negative part of the signed
sum is already controlled.  The absolute estimate gives an explicit excess
factor at all depths.  It does not assert that this factor stays bounded.

The analytic comparisons are those of ConreyBaluyotShiftDifferences,
ConreyBaluyotCRTDiscrepancy and ConreyBaluyotProductTail.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- The dimensionless loss after the two Lambert mass savings. -/
def movingCost (T : ℝ) (k : ℕ) : ℝ :=
  movingScale T k ^ 2 * (2 * movingSigma T k - 1) / T

theorem movingCost_eq {T : ℝ} (ht : 0 < T) (k : ℕ) :
    movingCost T k = T ^ (1 - 2 / (k : ℝ)) * (2 * k / Real.log T) := by
  have he : movingScale T k ^ 2 / T = T ^ (1 - 2 / (k : ℝ)) := by
    rw [Real.rpow_def_of_pos ht, movingScale, sq, ← Real.exp_add, div_eq_iff ht.ne']
    conv_rhs => rhs; rw [← Real.exp_log ht]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [movingCost, ← he, movingSigma]
  ring

theorem movingResidueRows_cost {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingResidueRows T k| ≤ 6144 * movingCost T k * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), movingSharp_lengths hB, movingLength_bounds hB]
    with T ht hlen hy
  intro k hk hb
  obtain ⟨hs, hs1, _, hy0, _, _, _⟩ := hlen k hk hb
  have hw := moving_weight_half ht hk (hy k hk hb).1
  have ht0 := zero_lt_one.trans ht
  unfold movingResidueRows
  dsimp only
  apply (residueRows_l1 ht0 hs hs1.le hy0 hw _ _ _).trans_eq
  rw [movingCost, ← moving_exponential_power ht]
  field_simp

/-- Keep the signed approximation error. There is no absolute value on the rows. -/
def movingRowRemainder (T : ℝ) (k : ℕ) : ℝ :=
  movingEnergy T k - 1024 * Real.pi * T * movingResidueRows T k

theorem movingEnergy_rows_eq (T : ℝ) (k : ℕ) :
    movingEnergy T k = 1024 * Real.pi * T * movingResidueRows T k + movingRowRemainder T k := by
  unfold movingRowRemainder
  ring

theorem movingRowRemainder_upper {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingRowRemainder T k ≤ C * T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨A, hA, ha⟩ := moving_tail_comparison hB
  refine ⟨A + 2 * (256 * Real.pi * 11844 * (4 * Real.exp 2 + 4) + 2704) +
    1024 * Real.pi * (163 * (8 * Real.exp 2 + 8) + 34), by positivity, ?_⟩
  filter_upwards [ha, movingTailEnergy_le_differences hB, shiftDifferences_le_residueRows hB,
    eventually_gt_atTop (0 : ℝ)] with T he hd hr ht
  intro k hk hb
  unfold movingRowRemainder
  linarith only [(he k hk hb).1, hd k hk hb,
    mul_le_mul_of_nonneg_left (hr k hk hb) (by positivity : 0 ≤ Real.pi * T)]

/-- The other side of the arithmetic estimate is unconditional at any width. -/
theorem movingResidueRows_lower {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      -(C * Real.exp (-2 * (k : ℝ))) ≤ movingResidueRows T k := by
  obtain ⟨A, hA, ha⟩ := movingRowRemainder_upper hB
  refine ⟨A / (1024 * Real.pi), by positivity, ?_⟩
  filter_upwards [ha, eventually_gt_atTop (0 : ℝ)] with T hh ht
  intro k hk hb
  have hn : 0 ≤ movingEnergy T k :=
    intervalIntegral.integral_nonneg (by linarith : T / 2 ≤ T) (fun _ _ => sq_nonneg _)
  have h := hh k hk hb
  unfold movingRowRemainder at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1024 * Real.pi * T)
  rw [show 1024 * Real.pi * T * -(A / (1024 * Real.pi) * Real.exp (-2 * (k : ℝ))) =
    -(A * T * Real.exp (-2 * (k : ℝ))) by field_simp]
  linarith only [h, hn]

theorem movingEnergy_cost_upper {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingEnergy T k ≤ (C + 1024 * Real.pi * 6144 * movingCost T k) *
        T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨C, hc, h⟩ := movingRowRemainder_upper hB
  refine ⟨C, hc, ?_⟩
  filter_upwards [h, movingResidueRows_cost hB, eventually_gt_atTop (0 : ℝ)] with T he hr ht
  intro k hk hb
  have h' := he k hk hb
  unfold movingRowRemainder at h'
  linarith only [h', mul_le_mul_of_nonneg_left (abs_le.mp (hr k hk hb)).2
    (by positivity : 0 ≤ Real.pi * T)]

theorem moving_energy_of_residue_upper {B : ℝ} (hB : 0 < B) {K H : ℝ} (hK : 0 ≤ K)
    (hu : ∀ T : ℝ, H ≤ T → T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
        movingResidueRows T k ≤ K * Real.exp (-2 * (k : ℝ))) :
    MovingEnergyUpper B := by
  obtain ⟨C, hC, h⟩ := movingRowRemainder_upper hB
  obtain ⟨U, hU⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨C + 1024 * Real.pi * K, max H U, by positivity, ?_⟩
  intro T ht hd k hk hb
  obtain ⟨hh, hv⟩ := max_le_iff.mp ht
  obtain ⟨he, ht0⟩ := hU T hv
  have h' := he k hk hb
  unfold movingRowRemainder at h'
  linarith only [h', mul_le_mul_of_nonneg_left (hu T hh hd k hk hb)
    (by positivity : 0 ≤ Real.pi * T)]

end RiemannResearch.Analysis.ConreyBaluyot
