/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Exact localization of the generalized von Mangoldt sum

This is the three-term cancellation in the quadratic Selberg catalog.
The starting point is the finite sum F, with its natural-number cutoff.
-/

noncomputable section
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

private def edge (x n : ℕ) : ℝ :=
  if n ≤ x then 1 / (n : ℝ) - 1 / x else 0

private theorem extend_F {x y : ℕ} (h : x ≤ y) :
    F x = ∑ n ∈ Finset.Icc 1 y, lambdaTwo n * edge x n := by
  classical
  unfold F
  rw [← Finset.sum_subset (s₁ := Finset.Icc 1 x) (s₂ := Finset.Icc 1 y)
    (fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans h⟩)
    (f := fun n => lambdaTwo n * edge x n) (by
      intro n hn hn'
      have he : ¬ n ≤ x := fun hnx => hn' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hnx⟩)
      simp [edge, he])]
  exact Finset.sum_congr rfl fun n hn => by simp [edge, (Finset.mem_Icc.mp hn).2]

private theorem window_edge {x n : ℕ} (hx : 0 < x) (hn : 0 < n) (hu : n ≤ 4 * x) :
    window (2 * (x : ℝ)) n =
      2 * (x : ℝ) * (2 * edge (4 * x) n - 3 * edge (2 * x) n + edge x n) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hx' : 0 < (x : ℝ) := by positivity
  have h₄ : (n : ℝ) ≤ 4 * x := by exact_mod_cast hu
  unfold window edge
  rw [if_pos hu]
  by_cases h : n ≤ x
  · have h' : (n : ℝ) ≤ x := by exact_mod_cast h
    rw [if_pos (show n ≤ 2 * x by omega), if_pos h,
      max_eq_left (min_le_of_left_le (sub_nonpos.mpr ((le_div_iff₀ hn').mpr (by linarith))))]
    push_cast
    field_simp
    ring
  rw [if_neg h]
  have h' : (x : ℝ) < n := by exact_mod_cast lt_of_not_ge h
  by_cases hm : n ≤ 2 * x
  · have hm' : (n : ℝ) ≤ 2 * x := by exact_mod_cast hm
    rw [if_pos hm, min_eq_left (by field_simp; linarith),
      max_eq_right (by field_simp; linarith)]
    push_cast
    field_simp
    ring
  have hm' : 2 * (x : ℝ) < n := by exact_mod_cast lt_of_not_ge hm
  rw [if_neg hm, min_eq_right (by field_simp; linarith),
    max_eq_right (by field_simp; linarith)]
  push_cast
  field_simp
  ring

theorem three_scales {x : ℕ} (hx : 0 < x) :
    (∑ n ∈ Finset.Icc 1 (4 * x), window (2 * (x : ℝ)) n * lambdaTwo n) =
      2 * (x : ℝ) * (2 * F (4 * x) - 3 * F (2 * x) + F x) := by
  rw [extend_F (le_refl (4 * x)), extend_F (show 2 * x ≤ 4 * x by omega),
    extend_F (show x ≤ 4 * x by omega), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [window_edge hx (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2]
  ring

theorem residual_three_scales (j : ℕ) :
    residual (j + 1) =
      let X := 2 * (2 : ℝ) ^ j
      let L := Real.log 2
      (X * (2 * F (4 * 2 ^ j) - 3 * F (2 * 2 ^ j) + F (2 ^ j)) -
        2 * X * L * (Real.log X - Real.eulerMascheroniConstant + 3 * L / 2 - 1)) /
        (Real.sqrt X * Real.log X) := by
  unfold residual
  dsimp only
  rw [show (2 : ℕ) ^ (j + 1 + 1) = 4 * 2 ^ j by rw [pow_succ, pow_succ]; ring,
    show (2 : ℝ) ^ (j + 1) = 2 * ↑((2 : ℕ) ^ j) by push_cast; rw [pow_succ, mul_comm],
    three_scales (by positivity)]
  push_cast
  rfl

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.residual_three_scales' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_three_scales

end RiemannResearch.Analysis.QuadraticSelbergWindow
