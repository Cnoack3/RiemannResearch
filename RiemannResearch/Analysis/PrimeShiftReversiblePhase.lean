import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Two phases around a known prime

Source: user-provided reversible mask argument. Both sides use the same
scale at the anchor. We control the log defect and the change of scale.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

theorem log_shift_error {x y : ℝ} (hx4 : 4 ≤ x) (h : |y - x| ≤ 2) :
    |Real.log x + (y - x) / x - Real.log y| ≤ 8 / x ^ 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  rw [Real.log_div hx.ne' hy.ne'] at h2
  have e : (y - x) / x = y / x - 1 := by field_simp
  have ha : 0 ≤ Real.log x + (y - x) / x - Real.log y := by linarith
  rw [abs_of_nonneg ha]
  calc
    _ ≤ (y - x) ^ 2 / (x * y) := by
      have he : (y - x) ^ 2 / (x * y) = (y - x) / x + (x / y - 1) := by field_simp; ring
      rw [he]
      linarith
    _ ≤ 8 / x ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hb : (y - x) ^ 2 ≤ 4 := by nlinarith
      have hc : x ≤ 2 * y := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg x),
        mul_le_mul_of_nonneg_left hc hx.le]

theorem cos_shift_error {x y t H : ℝ} (hx : 4 ≤ x)
    (h : |y - x| ≤ 2) (ht : |t| ≤ 2 * H) :
    |Real.cos (t * (Real.log x + (y - x) / x)) - Real.cos (t * Real.log y)| ≤
      16 * H / x ^ 2 := by
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [← mul_sub, abs_mul]
  have hH : 0 ≤ H := by linarith [abs_nonneg t]
  refine (mul_le_mul ht (log_shift_error hx h)
    (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

def correction (x y : ℝ) := (Real.sqrt x / Real.sqrt y) * (Real.log y / Real.log x)

theorem correction_bound {x y : ℝ} (hx4 : 4 ≤ x) (hL : 1 ≤ Real.log x)
    (h : |y - x| ≤ 2) : |correction x y - 1| ≤ 12 / x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  let u := Real.sqrt x / Real.sqrt y
  have hu0 : 0 ≤ u := by unfold u; positivity
  have h1 : |u - 1| ≤ 4 / x := by
    calc
      _ ≤ |u - 1| * |u + 1| := le_mul_of_one_le_right (abs_nonneg _) (by
        linarith [le_abs_self (u + 1)])
      _ = |x - y|/y := by
        rw [← abs_mul, show (u - 1) * (u + 1) = u ^ 2 - 1 by ring]
        unfold u
        rw [div_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, div_sub_one hy.ne',
          abs_div, abs_of_pos hy]
      _ ≤ _ := by
        rw [abs_sub_comm, div_le_div_iff₀ hy hx]
        nlinarith [mul_le_mul_of_nonneg_right h hx.le]
  have h2 : |Real.log y / Real.log x - 1| ≤ 4 / x := by
    have hxL : 0 < Real.log x := by linarith
    rw [div_sub_one hxL.ne', abs_div, abs_of_pos hxL]
    apply (div_le_self (abs_nonneg _) hL).trans
    have he := abs_le.mp (log_shift_error hx4 h)
    have hd := abs_le.mp (show |(y - x) / x| ≤ 2 / x by
      rw [abs_div, abs_of_pos hx]
      exact div_le_div_of_nonneg_right h hx.le)
    have he' : 8 / x ^ 2 ≤ 2 / x := by field_simp; linarith
    rw [abs_le]
    constructor <;> linarith [he.1, he.2, hd.1, hd.2, show 4 / x = 2 / x + 2 / x by ring]
  have h3 : |u| ≤ 2 := by
    rw [abs_of_nonneg hu0]
    linarith [(abs_le.mp h1).2, (div_le_one hx).mpr hx4]
  change |u * (Real.log y / Real.log x) - 1| ≤ _
  rw [show u * (Real.log y / Real.log x) - 1 =
        u * (Real.log y / Real.log x - 1) + (u - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)) h1).trans ?_
  exact le_of_eq (by ring)

end RiemannResearch.Analysis.PrimeShift.Reversible
