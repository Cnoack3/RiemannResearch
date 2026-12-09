import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite summation estimates for the Pareto integer-cell comparison.
Source: the physical cell proof in the supplied positive-band note and the full-cell sine comparison. The low block starts at site 1. In the high block `a` is its first index,
so for real height `T` one can set `a = floor T + 1`. -/
namespace RiemannResearch.ParetoCellBounds

open scoped BigOperators

theorem low_cell_sum (H : ℕ) :
    (∑ j ∈ Finset.range H, 4 * ((j : ℝ) + 2)) =
      2 * (H : ℝ) * ((H : ℝ) + 3) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Aggregate of the endpoint bounds for the low cells of the band probe. -/
theorem low_cell_energy_le (H : ℕ) (T L : ℝ)
    (hT : 1 ≤ T) (hH : (H : ℝ) ≤ T) (hL : 0 < L) :
    (∑ j ∈ Finset.range H, 4 * ((j : ℝ) + 2)) /
      (L * (T ^ 2 + 1 / 4)) ≤ 8 / L := by
  have hden : 0 < T ^ 2 + 1 / 4 := by positivity
  rw [low_cell_sum, div_le_div_iff₀ (mul_pos hL hden) hL]
  have hprod : (H : ℝ) * ((H : ℝ) + 3) ≤ T * (T + 3) :=
    mul_le_mul hH (by linarith) (by positivity) (by linarith)
  have hTT : 0 ≤ T * (T - 1) := mul_nonneg (by linarith) (by linarith)
  have hnum : 2 * (H : ℝ) * ((H : ℝ) + 3) ≤ 8 * (T ^ 2 + 1 / 4) := by
    nlinarith [hprod, hTT]
  nlinarith [mul_le_mul_of_nonneg_right hnum hL.le]

private theorem reciprocal_square_step (x : ℝ) (hx : 1 ≤ x) :
    1 / x ^ 2 ≤ 2 * (1 / x - 1 / (x + 1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  calc
    1 / x ^ 2 ≤ 2 / (x * (x + 1)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hx0) (mul_pos hx0 hx1)]
      nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx)]
    _ = 2 * (1 / x - 1 / (x + 1)) := by
      field_simp [hx0.ne', hx1.ne'] <;> ring

/-- The upper endpoint remains explicit in the telescoping estimate. -/
theorem reciprocal_square_block (a : ℝ) (ha : 1 ≤ a) (k : ℕ) :
    (∑ j ∈ Finset.range k, 1 / (a + (j : ℝ)) ^ 2) ≤
      2 * (1 / a - 1 / (a + (k : ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : 0 ≤ (k : ℝ) := by positivity
    have hs := reciprocal_square_step (a + (k : ℝ)) (by linarith)
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc a (k : ℝ) 1]
    linarith

/-- A pointwise high-cell cost of `C*T/(L*m^2)` sums to at most `2*C/L`,
independently of the number of retained physical cells. -/
theorem high_cell_block (a T L C : ℝ) (k : ℕ) (e : ℕ → ℝ)
    (ha : 1 ≤ a) (hT : 0 ≤ T) (hTa : T ≤ a) (hL : 0 < L) (hC : 0 ≤ C)
    (he : ∀ j ∈ Finset.range k, e j ≤ (C * T / L) * (1 / (a + (j : ℝ)) ^ 2)) :
    (∑ j ∈ Finset.range k, e j) ≤ 2 * C / L := by
  have ha0 : 0 < a := by linarith
  have hr := reciprocal_square_block a ha k
  have htail : 0 ≤ 1 / (a + (k : ℝ)) := by positivity
  have hsum : (∑ j ∈ Finset.range k, 1 / (a + (j : ℝ)) ^ 2) ≤ 2 / a := by
    calc
      _ ≤ 2 * (1 / a - 1 / (a + (k : ℝ))) := hr
      _ ≤ 2 * (1 / a) := mul_le_mul_of_nonneg_left (sub_le_self _ htail) (by norm_num)
      _ = 2 / a := by ring
  calc
    (∑ j ∈ Finset.range k, e j) ≤
        ∑ j ∈ Finset.range k, (C * T / L) * (1 / (a + (j : ℝ)) ^ 2) :=
      Finset.sum_le_sum he
    _ = (C * T / L) * (∑ j ∈ Finset.range k, 1 / (a + (j : ℝ)) ^ 2) :=
      (Finset.mul_sum ..).symm
    _ ≤ (C * T / L) * (2 / a) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * C / L) * (T / a) := by ring
    _ ≤ (2 * C / L) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one ha0).2 hTa) (by positivity)
    _ = 2 * C / L := mul_one _

/-- The same calculation controls errors in any normed additive group. -/
theorem high_cell_norm_sum {E : Type*} [SeminormedAddCommGroup E]
    (a T L C : ℝ) (k : ℕ) (v : ℕ → E)
    (ha : 1 ≤ a) (hT : 0 ≤ T) (hTa : T ≤ a) (hL : 0 < L) (hC : 0 ≤ C)
    (hv : ∀ j ∈ Finset.range k, ‖v j‖ ≤ (C * T / L) * (1 / (a + (j : ℝ)) ^ 2)) :
    ‖∑ j ∈ Finset.range k, v j‖ ≤ 2 * C / L :=
  (norm_sum_le _ _).trans (high_cell_block a T L C k (fun j => ‖v j‖) ha hT hTa hL hC hv)

/-- Reciprocation maps a half-open Pareto cell to the opposite half-open interval. -/
theorem reciprocal_cell_iff {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    (m ≤ x ∧ x < m + 1) ↔ (1 / (m + 1) < 1 / x ∧ 1 / x ≤ 1 / m) := by
  have hm1 : 0 < m + 1 := by linarith
  rw [div_lt_div_iff₀ hm1 hx, div_le_div_iff₀ hx hm]
  simpa only [one_mul] using (and_comm : (m ≤ x ∧ x < m + 1) ↔ _)

/-- The reciprocal interval has precisely the original physical cell mass. -/
theorem reciprocal_cell_length {m : ℝ} (hm : 0 < m) :
    1 / m - 1 / (m + 1) = 1 / (m * (m + 1)) := by
  have hm1 : 0 < m + 1 := by linarith
  field_simp [hm.ne', hm1.ne']
  <;> ring

end RiemannResearch.ParetoCellBounds
