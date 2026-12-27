/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# An explicit harmonic tail for the archimedean contribution

The quantity (Hₙ + 1) / n decreases by at least Hₙ / (n(n + 1)).
Starting at n = 2 costs exactly 5/4. Finite prefixes suffice for
the nonnegative sum estimates in the multiplicity calculation.
-/

noncomputable section
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private theorem harmonic_nonneg_real (n : ℕ) : 0 ≤ (_root_.harmonic n : ℝ) := by
  unfold _root_.harmonic
  positivity

private theorem harmonic_step (n : ℕ) (hn : 2 ≤ n) :
    (_root_.harmonic n : ℝ) / (((n : ℝ) + 1) * (n : ℝ)) +
      ((_root_.harmonic (n + 1) : ℝ) + 1) / ((n : ℝ) + 1) ≤
    ((_root_.harmonic n : ℝ) + 1) / (n : ℝ) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [harmonic_succ]
  push_cast
  field_simp
  linarith

private theorem harmonic_remainder (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Finset.range N, if 2 ≤ n then
      (_root_.harmonic n : ℝ) / (((n : ℝ) + 1) * (n : ℝ)) else 0) +
      ((_root_.harmonic N : ℝ) + 1) / (N : ℝ) ≤ 5 / 4 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ, _root_.harmonic]
  | succ n hn ih =>
    rw [Finset.sum_range_succ, if_pos hn, Nat.cast_succ]
    linarith only [ih, harmonic_step n hn]

theorem harmonic_tail (N : ℕ) :
    (∑ n ∈ Finset.range N, if 2 ≤ n then
      (_root_.harmonic n : ℝ) / (((n : ℝ) + 1) * (n : ℝ)) else 0) ≤ 5 / 4 := by
  by_cases hN : 2 ≤ N
  · exact le_trans (le_add_of_nonneg_right
      (div_nonneg (add_nonneg (harmonic_nonneg_real N) zero_le_one) (Nat.cast_nonneg _)))
      (harmonic_remainder N hN)
  · have hsmall : N = 0 ∨ N = 1 := by omega
    rcases hsmall with rfl | rfl <;> norm_num [Finset.sum_range_succ]

theorem harmonic_tail_sq (N : ℕ) :
    (∑ n ∈ Finset.range N, if 2 ≤ n then
      (_root_.harmonic n : ℝ) / (((n : ℝ) + 1) ^ 2) else 0) ≤ 5 / 4 := by
  apply le_trans _ (harmonic_tail N)
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs with hn
  · have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact div_le_div_of_nonneg_left (harmonic_nonneg_real n) (by positivity) (by nlinarith)
  · exact le_rfl

/-- The head is short enough to evaluate by rational arithmetic. -/
theorem harmonic_sixteen :
    8 / 5 ≤ (_root_.harmonic 16 : ℝ) ∧ (_root_.harmonic 16 : ℝ) ≤ 17 / 5 := by
  norm_num [_root_.harmonic, Finset.sum_range_succ]

theorem harmonic_after_sixteen (n : ℕ) (hn : 16 ≤ n) :
    2 ≤ (_root_.harmonic n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [_root_.harmonic, Finset.sum_range_succ]
  | succ n hn ih =>
    rw [harmonic_succ]
    push_cast
    linarith only [ih, show 0 ≤ ((n : ℝ) + 1)⁻¹ by positivity]

theorem shifted_harmonic_nonneg (n : ℕ) (hn : 16 ≤ n) :
    0 ≤ (_root_.harmonic n : ℝ) - 8 / 5 := by
  linarith only [harmonic_after_sixteen n hn]

private theorem shifted_step (n : ℕ) (hn : 16 ≤ n) :
    ((_root_.harmonic n : ℝ) - 8 / 5) / ((n : ℝ) + 1) ^ 2 +
      ((_root_.harmonic (n + 1) : ℝ) - 3 / 5) / ((n : ℝ) + 1) ≤
    ((_root_.harmonic n : ℝ) - 3 / 5) / (n : ℝ) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := shifted_harmonic_nonneg n hn
  rw [harmonic_succ]
  push_cast
  field_simp
  linarith

/-- Retain the shift that comes from the archimedean contribution
at the even integers. The sum begins at index K for every K ≥ 16. -/
theorem shifted_tail_from {K : ℕ} (hK : 16 ≤ K) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((_root_.harmonic (K + n) : ℝ) - 8 / 5) /
      (((K + n : ℕ) : ℝ) + 1)^2) ≤ ((_root_.harmonic K : ℝ) - 3 / 5) / (K : ℝ) := by
  have h (k : ℕ) :
      (∑ n ∈ Finset.range k, ((_root_.harmonic (K + n) : ℝ) - 8 / 5) /
        (((K + n : ℕ) : ℝ) + 1)^2) +
        ((_root_.harmonic (K + k) : ℝ) - 3 / 5) / ((K + k : ℕ) : ℝ) ≤
          ((_root_.harmonic K : ℝ) - 3 / 5) / (K : ℝ) := by
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, Nat.cast_succ]
      linarith only [ih, shifted_step (K + k) (by omega)]
  have hn : 0 ≤ (_root_.harmonic (K + N) : ℝ) - 3 / 5 := by
    linarith only [shifted_harmonic_nonneg (K + N) (by omega)]
  exact le_trans (le_add_of_nonneg_right (div_nonneg hn (Nat.cast_nonneg _))) (h N)

theorem shifted_tail (N : ℕ) :
    (∑ n ∈ Finset.range N, ((_root_.harmonic (16 + n) : ℝ) - 8 / 5) /
      (((16 + n : ℕ) : ℝ) + 1)^2) ≤ 7 / 40 := by
  refine (shifted_tail_from (K := 16) le_rfl N).trans ?_
  rw [Nat.cast_ofNat]
  linarith only [harmonic_sixteen.2]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.harmonic_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_tail

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.harmonic_tail_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_tail_sq

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.harmonic_sixteen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_sixteen

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.harmonic_after_sixteen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_after_sixteen

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.shifted_harmonic_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_harmonic_nonneg

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.shifted_tail_from' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_tail_from

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.shifted_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_tail

end RiemannResearch.Analysis.QuadraticSelbergWindow
