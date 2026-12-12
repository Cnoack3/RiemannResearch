/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotShiftDifferences
import RiemannResearch.Analysis.HaarLogWindow

/-!
# Paired shift weights with the first omitted half-step

In each row the defect from -1 is a sum of nonnegative second
differences of the tent. Telescoping only the even differences
bounds this defect by half the mesh. This extra power makes the
upper-end correction summable without a logarithmic loss.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open TentFourierIntegral HaarLogWindow

def pairedMass (T : ℝ) (J r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 * J), shiftWeight T r (i + 1)

private theorem middle_tent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * tent 1 ((u + v) / 2) ≤ tent 1 u + tent 1 v := by
  unfold tent
  rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (by positivity : 0 ≤ (u + v) / 2)]
  rcases le_total (1 - (u + v) / 2) 0 with h | h
  · rw [max_eq_right h]
    linarith only [le_max_right (1 - u) 0, le_max_right (1 - v) 0]
  · rw [max_eq_left h]
    linarith only [le_max_left (1 - u) 0, le_max_left (1 - v) 0]

private theorem half_step (T : ℝ) (r i : ℕ) :
    tent 2 (T * i / r) = 2 * tent 1 (T * i / (2 * r)) := by
  unfold tent
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero, mul_sub, mul_one]
  have he : 2 * |T * i / (2 * (r : ℝ))| = |T * i / r| := by
    calc
      _ = |2 * (T * i / (2 * (r : ℝ)))| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = _ := by congr 1; ring
  rw [he]

theorem pairedMass_defect {T : ℝ} (ht : 0 < T) {r J : ℕ} (hr : 0 < r)
    (hJ : (r : ℝ) ≤ T * J) :
    0 ≤ pairedMass T J r + 1 ∧ pairedMass T J r + 1 ≤ T / (2 * r) := by
  let v := fun i : ℕ => tent 1 (T * i / (2 * (r : ℝ)))
  have hmid (i : ℕ) : 2 * v (i + 1) ≤ v i + v (i + 2) := by
    dsimp only [v]
    have h := middle_tent (u := T * i / (2 * (r : ℝ))) (v := T * (i + 2 : ℕ) / (2 * (r : ℝ)))
      (by positivity) (by positivity)
    push_cast at h ⊢
    rw [show (T * i / (2 * (r : ℝ)) + T * ((i : ℝ) + 2) / (2 * r)) / 2 =
      T * ((i : ℝ) + 1) / (2 * r) by ring] at h
    exact h
  have hz (i : ℕ) (hi : 2 * J ≤ i) : v i = 0 := by
    apply tent_eq_zero_of_le_abs
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ (by positivity : 0 < 2 * (r : ℝ)), one_mul]
    have hi' : 2 * (J : ℝ) ≤ i := by exact_mod_cast hi
    linarith only [hJ, mul_le_mul_of_nonneg_left hi' ht.le]
  have h0 : v 0 = 1 := by simp [v, tent]
  have h1 : 1 - v 1 ≤ T / (2 * r) := by
    unfold v tent
    rw [Nat.cast_one, mul_one, abs_of_nonneg (by positivity : 0 ≤ T / (2 * r))]
    linarith only [le_max_left (1 - T / (2 * r)) (0 : ℝ)]
  let S (b : ℕ) := 4 * (∑ i ∈ Finset.range b, v (2 * (i + 1))) -
      2 * ∑ i ∈ Finset.range (2 * b), v (i + 1)
  have aux (b : ℕ) :
      0 ≤ S b + v 0 - v (2 * b) ∧
      S b + v 0 - v (2 * b) ≤ v 0 - v 1 - (v (2 * b) - v (2 * b + 1)) := by
    induction b with
    | zero => simp [S]
    | succ b ih =>
      have he : S (b + 1) = S b +
          2 * (v (2 * b + 2) - v (2 * b + 1)) := by
        unfold S
        rw [show 2 * (b + 1) = 2 * b + 1 + 1 by omega]
        simp only [Finset.sum_range_succ, Nat.mul_add, Nat.mul_one]
        ring
      rw [he, show 2 * (b + 1) = 2 * b + 2 by omega]
      constructor <;> linarith only [ih.1, ih.2, hmid (2 * b), hmid (2 * b + 1)]
  have he : pairedMass T J r = S J := by
    have h (i : ℕ) : shiftWeight T r i = 4 * v (2 * i) - 2 * v i := by
      rw [shiftWeight, kernel, half_step]
      unfold v
      push_cast
      rw [show T * (2 * (i : ℝ)) / (2 * r) = T * i / r by ring]
    unfold pairedMass S
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [two_mul J, Finset.sum_range_add]
    have htail : (∑ i ∈ Finset.range J, v (2 * (J + i + 1))) = 0 :=
      Finset.sum_eq_zero fun i _ => hz _ (by omega)
    rw [htail, add_zero]
  have h := aux J
  rw [hz _ le_rfl, hz _ (by omega : 2 * J ≤ 2 * J + 1), h0] at h
  rw [he]
  constructor <;> linarith only [h.1, h.2, h1]

end RiemannResearch.Analysis.ConreyBaluyot
