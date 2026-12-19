import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # Exact truncation by active neighbour rank

After selecting m sites there are (m-k) positive-part pairs of rank
difference k. All units of the truncation error have the same sign.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.AlternatingGaps

def rankSum (m K : ℕ) : ℝ :=
  ∑ j ∈ range K, (-1 : ℝ)^j * ((m - (j+1) : ℕ) : ℝ)

def rankDebt (m K : ℕ) : ℝ := (((m - K) / 2 : ℕ) : ℝ)

theorem rank_exact (m K : ℕ) :
    rankSum m K + (-1 : ℝ)^K * rankDebt m K = ((m / 2 : ℕ) : ℝ) := by
  induction K with
  | zero => simp [rankSum, rankDebt]
  | succ K ih =>
    have he : rankDebt m K + rankDebt m (K+1) = ((m - (K+1) : ℕ) : ℝ) := by
      unfold rankDebt
      exact_mod_cast (show (m-K)/2 + (m-(K+1))/2 = m-(K+1) by omega)
    rw [← ih, rankSum, sum_range_succ, ← he, pow_succ, rankSum]
    ring

theorem rank_sharp (m K : ℕ) (hk : 1 ≤ K) :
    4 * (2 * (K : ℝ) - 1) * rankDebt m K ≤ (m : ℝ) * (m - 1) := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  by_cases hm : m ≤ K
  · rw [rankDebt, Nat.sub_eq_zero_of_le hm]
    by_cases h : m = 0
    · simp [h]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    simp only [Nat.zero_div, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by positivity) (by linarith)
  have hd : 2 * rankDebt m K ≤ (m : ℝ) - K := by
    rw [rankDebt, ← Nat.cast_sub (le_of_lt (lt_of_not_ge hm))]
    exact_mod_cast (show 2 * ((m - K) / 2) ≤ m - K by omega)
  have hq : 0 ≤ ((m : ℝ) - 2*K) * (m - 2*K + 1) := by
    by_cases h : 2*K ≤ m
    · have h' : 2 * (K : ℝ) ≤ m := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have h' : (m : ℝ) + 1 ≤ 2 * K := by exact_mod_cast (show m + 1 ≤ 2*K by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * (K : ℝ) - 1 by linarith), hq]

/-- At rank one there is a stronger constant, attained at three sites. -/
theorem rank_one (m : ℕ) : 6 * rankDebt m 1 ≤ (m : ℝ) * (m - 1) := by
  by_cases h : m < 3
  · interval_cases m <;> norm_num [rankDebt]
  have hm : (3 : ℝ) ≤ m := by exact_mod_cast (le_of_not_gt h)
  have hd : 2 * rankDebt m 1 ≤ (m : ℝ) - 1 := by
    rw [rankDebt, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ m by omega)]
    exact_mod_cast (show 2 * ((m - 1) / 2) ≤ m - 1 by omega)
  linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ (m : ℝ)-1 by linarith)]

/-- Combining disjoint tests adds one pair exactly when both counts are odd. -/
theorem two_cell (a b : ℕ) :
    (a + b) / 2 = a / 2 + b / 2 + (a % 2) * (b % 2) := by
  rcases Nat.mod_two_eq_zero_or_one a with h|h <;> rw [h] <;> omega

theorem parity_series (m K : ℕ) :
    (-1 : ℝ)^m - 1 =
      -2 * (m : ℝ) + 4 * (rankSum m K + (-1 : ℝ)^K * rankDebt m K) := by
  rw [rank_exact]
  have he : (-1 : ℝ)^m = (-1 : ℝ)^(m%2) := by
    conv_lhs => rw [← Nat.mod_add_div m 2, pow_add, pow_mul]
    norm_num
  rw [he]
  have hh : ((m%2 : ℕ) : ℝ) + 2 * ((m/2 : ℕ) : ℝ) = m := by
    exact_mod_cast Nat.mod_add_div m 2
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] at hh ⊢ <;>
    norm_num at hh ⊢ <;> linarith

end RiemannResearch.Analysis.AlternatingGaps
