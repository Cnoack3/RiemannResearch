/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergCurvedFrontier
import Mathlib.Tactic.LinearCombination

/-!
# Exact Selberg savings in the paper's cumulative Ingham majorant

The cumulative estimate in `INGHAM_DYADIC_ONE_LOG_20261125.md` has base
`B = T * log T`. Its use for the actual count is explicit in the final theorem.
This calculation retains both the curvature and the logarithm in the scale.
-/

noncomputable section
open Set
open RiemannResearch.Analysis.ZeroDensityRate

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The loss relative to the critical-line tangent has an exact quadratic factor. -/
theorem cumulative_ingham_curvature_identity {B d : ℝ} (hB : 0 < B) (hd : d ≤ 1 / 2) :
    B ^ (1 - inghamRate d) =
      B ^ (1 - (4 / 3) * d) * Real.exp (-(8 * d ^ 2 / (3 * (3 - 2 * d))) * Real.log B) := by
  have hden : 3 - 2 * d ≠ 0 := by linarith
  have hrate : inghamRate d = (4 / 3) * d + 8 * d ^ 2 / (3 * (3 - 2 * d)) := by
    change 4 * d / (3 - 2 * d) = _
    have hn : 3 - d * 2 ≠ 0 := by simpa only [mul_comm] using hden
    field_simp [hden, hn] <;> ring_nf <;> field_simp [hden, hn] <;> ring
  rw [Real.rpow_def_of_pos hB, Real.rpow_def_of_pos hB, ← Real.exp_add, hrate]
  congr 1
  ring

/-- At a positive displacement this is the exact test for a one-log slope
to fit under the cumulative Ingham majorant without a multiplicative loss. -/
theorem cumulative_ingham_le_oneLog_iff {T d : ℝ} (hT : 1 < T)
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (a : ℝ) :
    (T * Real.log T) ^ (1 - inghamRate d) ≤ T ^ (1 - a * d) * Real.log T ↔
      a * (3 - 2 * d) * Real.log T ≤ 4 * (Real.log T + Real.log (Real.log T)) := by
  have ht : 0 < T := zero_lt_one.trans hT
  have hl : 0 < Real.log T := Real.log_pos hT
  have hden : 0 < 3 - 2 * d := by linarith
  have he : Real.exp (Real.log (Real.log T)) = Real.log T := Real.exp_log hl
  rw [Real.rpow_def_of_pos (mul_pos ht hl), Real.rpow_def_of_pos ht]
  have hex : Real.exp (Real.log T * (1 - a * d)) * Real.log T =
      Real.exp (Real.log T * (1 - a * d) + Real.log (Real.log T)) := by
    rw [Real.exp_add, he]
  rw [hex, Real.exp_le_exp, Real.log_mul ht.ne' hl.ne']
  have hrate : inghamRate d * (3 - 2 * d) = 4 * d := by
    change (4 * d / (3 - 2 * d)) * (3 - 2 * d) = 4 * d
    exact div_mul_cancel₀ _ hden.ne'
  have hid :
      ((Real.log T + Real.log (Real.log T)) * (1 - inghamRate d) -
        (Real.log T * (1 - a * d) + Real.log (Real.log T))) * (3 - 2 * d) =
        (a * (3 - 2 * d) * Real.log T - 4 * (Real.log T + Real.log (Real.log T))) * d := by
    linear_combination -(Real.log T + Real.log (Real.log T)) * hrate
  constructor
  · intro h
    have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hden.le
    rw [hid] at hp
    exact sub_nonpos.mp (le_of_mul_le_mul_right (by simpa only [zero_mul] using hp) hd)
  · intro h
    have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le
    rw [← hid] at hp
    exact sub_nonpos.mp (le_of_mul_le_mul_right (by simpa only [zero_mul] using hp) hden)

/-- The curved majorant pays exactly the quadratic tangent cost in the
parameter c when the moving tilt is written using W = log (T log T).
The term 4c²/3 in the tilt remains after completing the square. -/
theorem cumulative_ingham_moving_tilt {B d : ℝ} (hB : 1 < B) (hd : d ≤ 1 / 2) (c : ℝ) :
    let W := Real.log B
    B ^ (1 - inghamRate d) ≤ B * Real.exp (2 * c ^ 2) *
      Real.exp (-((4 / 3) * (W + 2 * c * Real.sqrt W + c ^ 2)) * d) := by
  dsimp only
  let W := Real.log B
  have hW : 0 < W := Real.log_pos hB
  let s := Real.sqrt W
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hs2 : s ^ 2 = W := Real.sq_sqrt hW.le
  let r := 1 + c / s
  have hsupport := ingham_support_defect hd r
  have hprice : (4 / 3) * r ^ 2 * d ≤ inghamRate d + 2 * (r - 1) ^ 2 := by
    have hden : 0 < 1 - (2 / 3) * d := by linarith
    have hn : 0 ≤ 2 * (1 - r * (1 - (2 / 3) * d)) ^ 2 / (1 - (2 / 3) * d) := by positivity
    linarith only [hsupport, hn]
  have hr : W * r ^ 2 = W + 2 * c * s + c ^ 2 := by
    rw [← hs2]
    dsimp only [r]
    field_simp [hs.ne'] <;> ring
  have hc : W * (r - 1) ^ 2 = c ^ 2 := by
    rw [← hs2]
    dsimp only [r]
    field_simp [hs.ne'] <;> ring
  have he : W * (1 - inghamRate d) ≤ W + 2 * c ^ 2 -
      (4 / 3) * (W + 2 * c * s + c ^ 2) * d := by
    rw [← hr, ← hc]
    nlinarith only [mul_le_mul_of_nonneg_left hprice hW.le]
  have hB0 : 0 < B := zero_lt_one.trans hB
  rw [Real.rpow_def_of_pos hB0]
  calc
    _ ≤ Real.exp (W + 2 * c ^ 2 - (4 / 3) * (W + 2 * c * s + c ^ 2) * d) :=
      Real.exp_le_exp.mpr he
    _ = _ := by
      simp only [sub_eq_add_neg, Real.exp_add, W, s, Real.exp_log hB0, neg_mul]

/-- The actual count inherits the moving tilt once its cumulative paper
bound is supplied at the same abscissa and height. -/
theorem actual_moving_tilt_of_cumulative_ingham {T d C : ℝ} (hB : 1 < T * Real.log T)
    (hd : d ≤ 1 / 2) (hC : 0 ≤ C)
    (hcount : rightInclusiveCount T (1 / 2 + d) ≤ C * (T * Real.log T) ^ (1 - inghamRate d))
    (c : ℝ) :
    let W := Real.log (T * Real.log T)
    rightInclusiveCount T (1 / 2 + d) ≤ C *
      ((T * Real.log T) * Real.exp (2 * c ^ 2) *
        Real.exp (-((4 / 3) * (W + 2 * c * Real.sqrt W + c ^ 2)) * d)) :=
  hcount.trans (mul_le_mul_of_nonneg_left (cumulative_ingham_moving_tilt hB hd c) hC)

/-- The existing kernel-checked all-height count gives the same tilt with its
two extra powers of log T and the microscopic total-count alternative. -/
theorem actual_moving_tilt_all_heights :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → 1 < T * Real.log T →
      ∀ d ∈ Icc (0 : ℝ) (1 / 2), ∀ c : ℝ,
        let B := T * Real.log T
        let W := Real.log B
        rightInclusiveCount T (1 / 2 + d) ≤ C * min B
          ((Real.log T) ^ 2 * (B * Real.exp (2 * c ^ 2) *
            Real.exp (-((4 / 3) * (W + 2 * c * Real.sqrt W + c ^ 2)) * d))) := by
  obtain ⟨C, hC, hcount⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨C, hC, ?_⟩
  intro T hT hB d hd c
  have ht : 0 < T := by linarith only [hT]
  have hL : 0 < Real.log T := Real.log_pos (by linarith only [hT])
  have hσ : 1 / 2 + d ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
  have h := hcount T hT (1 / 2 + d) hσ
  dsimp only at h ⊢
  rw [tExponent_eq_one_sub_rate d (by linarith only [hd.2])] at h
  apply h.trans (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hC.le)
  calc
    _ = (Real.log T) ^ 2 * (T * Real.log T) ^ (1 - inghamRate d) := by
      rw [Real.rpow_add hL, Real.mul_rpow ht.le hL.le, Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cumulative_ingham_moving_tilt hB hd.2 c) (sq_nonneg _)

#print axioms actual_moving_tilt_all_heights

end RiemannResearch.Analysis.ActualZeroOrdinate
