/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HaarLogWindow
import RiemannResearch.Analysis.ConreyBaluyotFiniteTail

/-!
# A signed short-shift condition for the moving tail

For the finite band (T, ⌈8T⌉ N], the upper bound from the difference of
two adjacent windows uses only distances less than 2/T in logarithmic
frequency. This forces integer separation less than 18 N. Every fixed
number of neighboring diagonals can be removed using the proved square
sum estimate. The remaining estimate is sufficient, with all its signs.
-/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open HaarLogWindow

def shiftEntry (T : ℝ) (k m n : ℕ) : ℝ :=
  (movingBandCoeff T k m * star (movingBandCoeff T k n) *
    (kernel (T * (Real.log n - Real.log m)) : ℂ)).re

def bandNear (T : ℝ) (k H : ℕ) : ℝ :=
  ∑ m ∈ movingBandSet T k, ∑ n ∈ movingBandSet T k,
    if |(n : ℝ) - m| ≤ H then shiftEntry T k m n else 0

def bandShifts (T : ℝ) (k H : ℕ) : ℝ :=
  ∑ m ∈ movingBandSet T k, ∑ n ∈ movingBandSet T k,
    if H < |(n : ℝ) - m| ∧ |(n : ℝ) - m| < 18 * (movingLength T k : ℝ) ∧
      |T * (Real.log n - Real.log m)| < 2 then shiftEntry T k m n else 0

theorem shortShift_le {T : ℝ} (ht : 2 ≤ T) {k m n : ℕ}
    (hm : m ∈ movingBandSet T k) (hn : n ∈ movingBandSet T k)
    (hf : |T * (Real.log n - Real.log m)| < 2) :
    |(n : ℝ) - m| < 18 * (movingLength T k : ℝ) := by
  have ht0 : 0 < T := by linarith
  have aux {i j : ℕ} (hi : i ∈ movingBandSet T k) (hj : j ∈ movingBandSet T k)
      (h : T * (Real.log i - Real.log j) < 2) :
      (i : ℝ) - j < 18 * (movingLength T k : ℝ) := by
    have hi0 : 0 < (i : ℝ) :=
      Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hi).1)
    have hj0 : 0 < (j : ℝ) :=
      Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hj).1)
    have hb : (i : ℝ) ≤ 9 * T * (movingLength T k : ℝ) := by
      have hc : (⌈8 * T⌉₊ : ℝ) ≤ 9 * T :=
        by linarith only [ht, Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * T)]
      have hu := (Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ioc.mp hi).2
      rw [eulerProductCut, Nat.cast_mul] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
    have hl := Real.log_le_sub_one_of_pos (div_pos hj0 hi0)
    rw [Real.log_div hj0.ne' hi0.ne', le_sub_iff_add_le, le_div_iff₀ hi0] at hl
    apply lt_of_mul_lt_mul_left _ ht0.le
    linarith only [mul_le_mul_of_nonneg_left hl ht0.le, mul_lt_mul_of_pos_right h hi0, hb]
  rw [abs_lt] at hf ⊢
  exact ⟨by linarith only [aux hm hn (by linarith only [hf.1])], aux hn hm hf.2⟩

theorem movingBand_gram_eq {T : ℝ} (ht : 2 ≤ T) (k H : ℕ) :
    gram (movingBandSet T k) (movingBandCoeff T k) (fun n => -Real.log n) T =
      bandNear T k H + bandShifts T k H := by
  unfold gram bandNear bandShifts
  rw [re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [show -Real.log m - -Real.log n = Real.log n - Real.log m by ring]
  change shiftEntry T k m n = _
  by_cases hc : |(n : ℝ) - m| ≤ H
  · simp [hc, not_lt.mpr hc]
  have hd := lt_of_not_ge hc
  by_cases hf : |T * (Real.log n - Real.log m)| < 2
  · rw [if_neg hc, if_pos ⟨hd, shortShift_le ht hm hn hf, hf⟩, zero_add]
  · rw [if_neg hc, if_neg (fun h => hf h.2.2), zero_add]
    simp [shiftEntry, kernel_vanish (le_of_not_gt hf)]

theorem movingBandEnergy_le_shifts {T : ℝ} (ht : 2 ≤ T) (k H : ℕ) :
    movingBandEnergy T k ≤ 128 * Real.pi * T * (bandNear T k H + bandShifts T k H) := by
  rw [← movingBand_gram_eq ht k H]
  have h := block_le_gram (movingBandSet T k) (movingBandCoeff T k) (fun n => -Real.log n)
    (by linarith : 0 < T)
  simpa only [movingBandEnergy, movingBand, polynomial, ofReal_neg] using h

private theorem shiftEntry_abs (T : ℝ) (k m n : ℕ) :
    |shiftEntry T k m n| ≤ ‖movingBandCoeff T k m‖ ^ 2 + ‖movingBandCoeff T k n‖ ^ 2 := by
  unfold shiftEntry
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (abs_kernel_le _) (by positivity)).trans
  linarith only [sq_nonneg (‖movingBandCoeff T k m‖ - ‖movingBandCoeff T k n‖)]

private theorem near_card (S : Finset ℕ) (m H : ℕ) :
    (S.filter (fun n : ℕ => |(n : ℝ) - m| ≤ H)).card ≤ 2 * H + 1 := by
  have h : S.filter (fun n : ℕ => |(n : ℝ) - m| ≤ H) ⊆ Finset.Icc (m - H) (m + H) := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := abs_le.mp (Finset.mem_filter.mp hn).2
    apply Finset.mem_Icc.mpr
    constructor
    · apply Nat.sub_le_iff_le_add.mpr
      exact_mod_cast (by linarith : (m : ℝ) ≤ n + (H : ℝ))
    · exact_mod_cast (by linarith : (n : ℝ) ≤ m + (H : ℝ))
  apply (Finset.card_le_card h).trans
  rw [Nat.card_Icc]
  omega

theorem bandNear_majorant (T : ℝ) (k H : ℕ) :
    (∑ m ∈ movingBandSet T k, ∑ n ∈ movingBandSet T k,
      if |(n : ℝ) - m| ≤ H then ‖movingBandCoeff T k m‖ ^ 2 + ‖movingBandCoeff T k n‖ ^ 2
      else 0) ≤ 2 * (2 * (H : ℝ) + 1) *
      (∑ n ∈ movingBandSet T k, ‖movingBandCoeff T k n‖ ^ 2) := by
  let S := movingBandSet T k
  let f := fun n => ‖movingBandCoeff T k n‖ ^ 2
  let w := fun m n : ℕ => if |(n : ℝ) - m| ≤ H then f m else 0
  have h : (∑ m ∈ S, ∑ n ∈ S, w m n) ≤ (2 * (H : ℝ) + 1) * ∑ m ∈ S, f m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    unfold w
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card S m H) (sq_nonneg _)
  trans ∑ m ∈ S, ∑ n ∈ S, (w m n + w n m)
  · apply Finset.sum_le_sum
    intro m _
    apply Finset.sum_le_sum
    intro n _
    dsimp only [w]
    rw [abs_sub_comm (m : ℝ) (n : ℝ)]
    split_ifs
    · exact le_rfl
    · simp
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun m n => w n m)]
  change _ ≤ 2 * (2 * (H : ℝ) + 1) * ∑ n ∈ S, f n
  linarith only [h]

theorem bandNear_abs (T : ℝ) (k H : ℕ) :
    |bandNear T k H| ≤ 2 * (2 * (H : ℝ) + 1) *
      (∑ n ∈ movingBandSet T k, ‖movingBandCoeff T k n‖ ^ 2) := by
  apply le_trans _ (bandNear_majorant T k H)
  unfold bandNear
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro n _
  split_ifs
  · exact shiftEntry_abs T k m n
  · simp

/-- All offsets through H are controlled at once. The constant is linear
in H, which is why the result suffices for each fixed H. -/
theorem bandNear_bound {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ∀ H : ℕ, |bandNear T k H| ≤
        4 * (2 * (H : ℝ) + 1) * (4 * Real.exp 2 + 4) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingBandDiagonal_bound hB, eventually_gt_atTop (0 : ℝ)] with T hd ht
  intro k hk hb H
  have h := (hd k hk hb).2
  unfold movingBandDiagonal at h
  have hs : (∑ n ∈ movingBandSet T k, ‖movingBandCoeff T k n‖ ^ 2) ≤
      2 * (4 * Real.exp 2 + 4) * Real.exp (-2 * (k : ℝ)) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [h]
  apply (bandNear_abs T k H).trans
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  exact le_of_eq (by ring)

def MovingShortShiftUpper (B : ℝ) (H : ℕ) : Prop :=
  ∃ K U : ℝ, 0 ≤ K ∧ ∀ T : ℝ, U ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      bandShifts T k H ≤ K * Real.exp (-2 * (k : ℝ))

/-- The short-shift estimate is sufficient on the same moving grid. -/
theorem moving_tail_of_shortShifts {B : ℝ} (hB : 0 < B) {H : ℕ}
    (hh : MovingShortShiftUpper B H) : MovingTailUpper B := by
  obtain ⟨K, U, hK, h⟩ := hh
  obtain ⟨V, hV⟩ := eventually_atTop.mp ((movingBand_comparison hB (le_refl (0 : ℝ))).and
    (bandNear_bound hB))
  let D := 4 * (2 * (H : ℝ) + 1) * (4 * Real.exp 2 + 4)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨256 * Real.pi * (D + K) + 2704, max U (max V 2), by positivity, ?_⟩
  intro T ht hd k hk hb
  obtain ⟨hu, hv, ht2⟩ := (max_le_iff.mp ht).imp id max_le_iff.mp
  have ht0 : 0 < T := by linarith
  have hc := ((hV T hv).1 k hk hb).1
  rw [Real.rpow_zero] at hc
  have hn : bandNear T k H ≤ D * Real.exp (-2 * (k : ℝ)) :=
    (le_abs_self _).trans ((hV T hv).2 k hk hb H)
  have he := (movingBandEnergy_le_shifts ht2 k H).trans
    (mul_le_mul_of_nonneg_left (add_le_add hn (h T hu hd k hk hb)) (by positivity))
  linarith only [hc, he]

theorem moving_energy_three_sevenths_of_shortShifts {H : ℕ}
    (hh : MovingShortShiftUpper (3 / 7) H) : MovingEnergyUpper (3 / 7) :=
  (moving_energy_iff_tail (by norm_num : (0 : ℝ) < 3 / 7)).mpr
    (moving_tail_of_shortShifts (by norm_num) hh)

end RiemannResearch.Analysis.ConreyBaluyot
