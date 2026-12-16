/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Local prime ranks and absolute discrepancy

Finite algebra for the prime-run criterion of The Critical Line, Height deficit.
In units of one sampled rank step, x i is the centered discrepancy just before
the i-th jump. The primitive of absolute value converts a linear fall from
x i + 1 to x (i+1) into a difference of potentials. Keep both boundary terms.
No zero-density or prime-distribution estimate is assumed or proved here.
-/

namespace RiemannResearch.PrimeRank
open Finset

noncomputable def potential (x : ℝ) : ℝ := x * |x| / 2

/-- The correction when a jump straddles zero. -/
theorem jump_eq (x : ℝ) :
    potential (x + 1) - potential x =
      |x + 1/2| + (max (1/2 - |x + 1/2|) 0)^2 := by
  unfold potential
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h, abs_of_nonneg (show 0 ≤ x + 1 by linarith),
      abs_of_nonneg (show 0 ≤ x + 1/2 by linarith), max_eq_right (by linarith)]
    ring
  by_cases k : x + 1 ≤ 0
  · rw [abs_of_nonpos (show x ≤ 0 by linarith), abs_of_nonpos k,
      abs_of_nonpos (show x + 1/2 ≤ 0 by linarith), max_eq_right (by linarith)]
    ring
  rw [abs_of_nonpos (show x ≤ 0 by linarith),
    abs_of_nonneg (show 0 ≤ x + 1 by linarith)]
  rcases le_total 0 (x + 1/2) with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos hx, max_eq_left (by linarith)]
    ring

/-- Exact total area for the consecutive falls, including the signed endpoints. -/
theorem run_area_eq (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (potential (x i + 1) - potential (x (i+1))) =
      (∑ i ∈ range n, (|x i + 1/2| + (max (1/2 - |x i + 1/2|) 0)^2)) +
        potential (x 0) - potential (x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, ← jump_eq]
    ring

/-- A bound in terms of the two endpoint readings and the sum of rank errors. -/
theorem run_area_le (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (potential (x i + 1) - potential (x (i+1))) ≤
      (∑ i ∈ range n, |x i + 1/2|) + (n : ℝ)/4 +
        ((x 0)^2 + (x n)^2)/2 := by
  have h (z : ℝ) : (max (1/2 - |z|) 0)^2 ≤ 1/4 := by
    have hu : max (1/2 - |z|) 0 ≤ 1/2 :=
      max_le (by linarith [abs_nonneg z]) (by linarith)
    nlinarith [le_max_right (1/2 - |z|) 0]
  have hp (z : ℝ) : |potential z| = z^2/2 := by
    unfold potential
    rw [abs_div, abs_mul, abs_abs, abs_of_pos (show (0:ℝ) < 2 by norm_num),
      ← sq, sq_abs]
  have hs : (∑ i ∈ range n, (max (1/2 - |x i + 1/2|) 0)^2) ≤ (n : ℝ)/4 := by
    calc
      _ ≤ ∑ _i ∈ range n, (1/4 : ℝ) := sum_le_sum fun i _ => h (x i + 1/2)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  rw [run_area_eq, sum_add_distrib]
  linarith [hp (x 0), hp (x n), le_abs_self (potential (x 0)),
    neg_le_abs (potential (x n))]

open Filter Topology MeasureTheory

theorem potential_deriv (x : ℝ) : HasDerivAt potential |x| x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have hd : HasDerivAt (fun y : ℝ => y * (-y) / 2) (-x) x := by
      convert! ((hasDerivAt_id' x).mul (hasDerivAt_id' x).neg).div_const 2 using 1
      simp only [Pi.neg_apply]
      ring
    rw [abs_of_neg h]
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp only [potential, abs_of_neg (show y < 0 from hy)]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun y : ℝ => |y| / 2) (𝓝[≠] (0 : ℝ)) (𝓝 |(0:ℝ)|) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({(0:ℝ)}ᶜ)) (show ContinuousAt (fun y : ℝ => |y| / 2) 0 by fun_prop))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hn : y ≠ 0 := hy
    simp [potential]
    field_simp
  · have hd : HasDerivAt (fun y : ℝ => y * y / 2) x x := by
      convert! ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2 using 1
      <;> ring
    rw [abs_of_pos h]
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    simp only [potential, abs_of_pos (show 0 < y from hy)]

/-- On each rank interval the counting error is a line of slope minus one. -/
theorem fall_area (a b c : ℝ) :
    (∫ t in a..b, |c - t|) = potential (c - a) - potential (c - b) := by
  have hd (t : ℝ) : HasDerivAt (fun y => -potential (c - y)) |c - t| t := by
    simpa [Function.comp_def] using!
      ((potential_deriv (c - t)).comp t ((hasDerivAt_id' t).const_sub c)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => |c - t|) by fun_prop).intervalIntegrable a b)]
  ring

end RiemannResearch.PrimeRank
