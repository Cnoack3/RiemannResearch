/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.WeightedSineFactorialTest
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Loss of an elementary symmetric coefficient under deletion

The list indices distinguish equal marks. The order is written as `k+1` so
that the first coefficient and the factorial denominator have their usual
values without truncated subtraction. Source: user-provided deletion argument.
-/

open Set
namespace RiemannResearch.Analysis.WeightedFactorialTest

private theorem coefficient_at_zero (l : List ℝ) : coefficient l 0 = 1 := by
  cases l <;> rfl

theorem coefficient_bounds_choose (l : List ℝ) (h : ∀ x ∈ l, x ∈ Icc (0 : ℝ) 1)
    (k : ℕ) : 0 ≤ coefficient l k ∧ coefficient l k ≤ (l.length.choose k : ℝ) := by
  induction l generalizing k with
  | nil => cases k <;> simp [coefficient]
  | cons w l ih =>
    have hw := h w (List.mem_cons_self ..)
    have hl : ∀ x ∈ l, x ∈ Icc (0 : ℝ) 1 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases k with
    | zero => simp [coefficient]
    | succ k =>
      have ho := ih hl k
      have hs := ih hl (k+1)
      have hp := mul_le_mul_of_nonneg_right hw.2 ho.1
      simp only [coefficient, List.length_cons, Nat.choose_succ_succ, Nat.cast_add, one_mul] at *
      exact ⟨add_nonneg hs.1 (mul_nonneg hw.1 ho.1), by linarith only [hs.2, ho.2, hp]⟩

private theorem sublist_loss_choose {s l : List ℝ} (hs : s.Sublist l)
    (h : ∀ x ∈ l, x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ coefficient l (k+1) - coefficient s (k+1) ∧
    coefficient l (k+1) - coefficient s (k+1) ≤
      ((l.length : ℝ) - s.length) * (l.length.choose k : ℝ) := by
  induction hs generalizing k with
  | slnil => simp [coefficient]
  | @cons s l w hs ih =>
    have hw := h w (List.mem_cons_self ..)
    have hl : ∀ x ∈ l, x ∈ Icc (0 : ℝ) 1 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hi := ih hl k
    have hc := coefficient_bounds_choose l hl k
    have hp := mul_le_mul_of_nonneg_right hw.2 hc.1
    have hlen : (s.length : ℝ) ≤ l.length := by exact_mod_cast hs.length_le
    have hmono : (l.length.choose k : ℝ) ≤ (l.length+1).choose k := by
      exact_mod_cast Nat.choose_le_choose k (Nat.le_succ l.length)
    have hm := mul_le_mul_of_nonneg_left hmono (show 0 ≤ (l.length : ℝ)+1-s.length by linarith)
    simp only [coefficient, List.length_cons, Nat.cast_add, Nat.cast_one, one_mul] at *
    constructor
    · linarith only [hi.1, mul_nonneg hw.1 hc.1]
    · apply le_trans _ hm
      linarith only [hi.2, hp, hc.2]
  | @cons_cons s l w hs ih =>
    have hw := h w (List.mem_cons_self ..)
    have hl : ∀ x ∈ l, x ∈ Icc (0 : ℝ) 1 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hi := ih hl k
    cases k with
    | zero => simpa [coefficient, coefficient_at_zero] using hi
    | succ k =>
      have hj := ih hl k
      have hp := mul_le_mul_of_nonneg_right hw.2 hj.1
      have he : coefficient (w::l) (k+1+1) - coefficient (w::s) (k+1+1) =
          (coefficient l (k+1+1) - coefficient s (k+1+1)) +
          w * (coefficient l (k+1) - coefficient s (k+1)) := by
        simp only [coefficient]; ring
      rw [he]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.choose_succ_succ, one_mul] at *
      exact ⟨add_nonneg hi.1 (mul_nonneg hw.1 hj.1), by linarith only [hi.2, hj.2, hp]⟩

/-- Deleting `d` of `n` marks loses at most `d * n^k / k!` at order `k+1`. -/
theorem coefficient_sublist_deletion {s l : List ℝ} (hs : s.Sublist l)
    (h : ∀ x ∈ l, x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ coefficient l (k+1) - coefficient s (k+1) ∧
    coefficient l (k+1) - coefficient s (k+1) ≤
      ((l.length : ℝ) - s.length) * ((l.length : ℝ)^k / k.factorial) := by
  obtain ⟨hn,hu⟩ := sublist_loss_choose hs h k
  have hlen : (s.length : ℝ) ≤ l.length := by exact_mod_cast hs.length_le
  refine ⟨hn, hu.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hlen))⟩
  exact Nat.choose_le_pow_div k l.length

end RiemannResearch.Analysis.WeightedFactorialTest
