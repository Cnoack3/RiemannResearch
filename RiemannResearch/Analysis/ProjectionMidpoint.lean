/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Rigidity at a common closed half-ball

An operator approximating two nested orthogonal projections within
distance one half is determined on the difference of their ranges.
The proof only requires that the two operators act as zero and identity
on the direction in question. Neither operator needs to be a projection
on the complementary directions.
-/

noncomputable section
namespace RiemannResearch.Analysis.ProjectionMidpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F P Q : E →L[ℝ] E} {x : E}

/-- The full parallelogram identity in every newly retained direction. -/
theorem error_identity (F : E →L[ℝ] E) (hpx : P x = 0) (hqx : Q x = x) :
    ‖F x - (1/2 : ℝ) • x‖ ^ 2 + (1/4 : ℝ) * ‖x‖ ^ 2 =
      (‖(F - P) x‖ ^ 2 + ‖(F - Q) x‖ ^ 2) / 2 := by
  simp only [sub_apply, hpx, hqx, sub_zero, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Quantitative stability, keeping the two approximation errors separate. -/
theorem midpoint_bound (F : E →L[ℝ] E) (hpx : P x = 0) (hqx : Q x = x) :
    ‖F x - (1/2 : ℝ) • x‖ ^ 2 ≤
      ((‖F - P‖ ^ 2 + ‖F - Q‖ ^ 2) / 2 - 1/4) * ‖x‖ ^ 2 := by
  have h (A : E →L[ℝ] E) : ‖A x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm x) _
  nlinarith only [error_identity F hpx hqx, h (F-P), h (F-Q)]

/-- The closed radius forces the midpoint on the entire new subspace. -/
theorem half_on_new_direction (hp : ‖F - P‖ ≤ 1/2) (hq : ‖F - Q‖ ≤ 1/2)
    (hpx : P x = 0) (hqx : Q x = x) : F x = (1/2 : ℝ) • x := by
  have hs : (‖F - P‖ ^ 2 + ‖F - Q‖ ^ 2) / 2 - 1/4 ≤ 0 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hp 2,
      pow_le_pow_left₀ (norm_nonneg _) hq 2]
  have h := (midpoint_bound F hpx hqx).trans
    (mul_nonpos_of_nonpos_of_nonneg hs (sq_nonneg _))
  by_contra hn
  exact h.not_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)))

/-- Any nonzero midpoint eigenvector forces a quarter defect. -/
theorem defect_of_half (hx : x ≠ 0) (h : F x = (1/2 : ℝ) • x) :
    1/4 ≤ ‖F - F.comp F‖ := by
  have he : (F - F.comp F) x = (1/4 : ℝ) • x := by
    rw [sub_apply, ContinuousLinearMap.comp_apply, h, map_smul, h, smul_smul, ← sub_smul]
    norm_num
  have hb := (F - F.comp F).le_opNorm x
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/4)] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hx)

/-- info: 'RiemannResearch.Analysis.ProjectionMidpoint.error_identity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms error_identity

/-- info: 'RiemannResearch.Analysis.ProjectionMidpoint.midpoint_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_bound

/-- info: 'RiemannResearch.Analysis.ProjectionMidpoint.half_on_new_direction'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_on_new_direction

/-- info: 'RiemannResearch.Analysis.ProjectionMidpoint.defect_of_half'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_of_half

end RiemannResearch.Analysis.ProjectionMidpoint
