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

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.harmonic_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_tail

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.harmonic_tail_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_tail_sq

end RiemannResearch.Analysis.QuadraticSelbergWindow
