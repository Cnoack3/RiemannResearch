/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ProjectionMidpoint
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.RH.ThresholdHilbertSpace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Midpoints of nested Pareto flags

The difference of the endpoint flags isolates exactly the new physical
directions. A simultaneous closed-half approximation is scalar there.
For a third flag between the endpoints, the signed deviations are
orthogonal, so the endpoint midpoint still attains the closed bound.
-/

noncomputable section
namespace RiemannResearch.Analysis.ProjectionMidpoint

open RiemannResearch.RH.Pareto ParetoFlag
local notation "H" => ThresholdHilbert

variable {m n : ℕ} {F : H →L[ℝ] H}

/-- The difference of nested flags spans precisely the newly retained
coordinate directions. Every vector in that range is a midpoint eigenvector. -/
theorem half_on_band (hmn : m ≤ n) (hm : ‖F - flag m‖ ≤ 1/2)
    (hn : ‖F - flag n‖ ≤ 1/2) (x : H) :
    F ((flag n - flag m) x) = (1/2 : ℝ) • (flag n - flag m) x := by
  apply half_on_new_direction hm hn
  · rw [sub_apply, map_sub, flag_min_left hmn, flag_apply, sub_self]
  · rw [sub_apply, map_sub, flag_apply, flag_min_right hmn]

theorem flag_defect (hmn : m < n) (hm : ‖F - flag m‖ ≤ 1/2)
    (hn : ‖F - flag n‖ ≤ 1/2) : 1/4 ≤ ‖F - F.comp F‖ := by
  have hx : ∃ x : H, (flag n - flag m) x ≠ 0 := by
    by_contra h
    have he : flag n - flag m = 0 := by
      ext x : 1
      exact not_ne_iff.mp fun hx => h ⟨x,hx⟩
    have hs := flag_norm_sub hmn.ne'
    rw [he, norm_zero] at hs
    exact zero_ne_one hs
  obtain ⟨x, hx⟩ := hx
  exact defect_of_half hx (half_on_band hmn.le hm hn x)

private theorem band_norm {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : H) :
    ‖((flag i - flag j) + (flag k - flag j)) x‖ = ‖(flag k - flag i) x‖ := by
  let u := flag i x - flag j x
  let v := flag k x - flag j x
  have h : inner ℝ u v = 0 := by
    unfold u v
    rw [inner_sub_left, flag_symmetric, flag_symmetric]
    simp only [map_sub, flag_min_left (hij.trans hjk), flag_min_left hij,
      flag_min_left hjk, flag_apply, sub_self]
  have h' : inner ℝ v u = 0 := by rw [real_inner_comm, h]
  change ‖u + v‖ = ‖flag k x - flag i x‖
  rw [show flag k x - flag i x = v - u by unfold u v; abel]
  have he : ‖u + v‖ ^ 2 = ‖v - u‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, h, h', add_zero, sub_zero, zero_add, zero_sub]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

/-- Twice the signed deviation of an intermediate flag from the
endpoint midpoint has norm at most one. -/
theorem flag_three {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    ‖(flag i - flag j) + (flag k - flag j)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [band_norm hij hjk]
  have hb : ‖flag k - flag i‖ ≤ 1 := by
    by_cases he : k = i
    · simp [he]
    · exact (flag_norm_sub he).le
  exact ((flag k - flag i).le_opNorm x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- info: 'RiemannResearch.Analysis.ProjectionMidpoint.half_on_band'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_on_band

/-- info: 'RiemannResearch.Analysis.ProjectionMidpoint.flag_defect'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_defect

/-- info: 'RiemannResearch.Analysis.ProjectionMidpoint.flag_three'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_three

end RiemannResearch.Analysis.ProjectionMidpoint
