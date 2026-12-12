import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# A grid test and its even sign correlations

Source: user-provided argument. In the powerset, j labels endpoint j+1.
The base sign occurs once per marked endpoint, hence every monomial
has even degree and the test is invariant under global sign reversal.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.FixedRankContour

/-- Average over characters of a sign vector. The index j denotes endpoint j+1. -/
def signGrid (m : ℕ) (s : ℕ → ℝ) : ℝ :=
  1 - (∏ j ∈ Finset.range m, (1 + s 0 * s (j+1))) / 2 ^ m

theorem signGrid_expand (m : ℕ) (s : ℕ → ℝ) :
    signGrid m s =
      (∑ A ∈ (Finset.range m).powerset, (1 - ∏ j ∈ A, s 0 * s (j+1))) / 2 ^ m := by
  unfold signGrid
  rw [Finset.prod_one_add, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset,
    Finset.card_range, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem signGrid_eq (m : ℕ) (s : ℕ → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    signGrid m s = if ∀ j ≤ m, s j = s 0 then 0 else 1 := by
  classical
  unfold signGrid
  split
  · rename_i h
    have e : (∏ j ∈ Finset.range m, (1 + s 0 * s (j+1))) = (2 : ℝ)^m := by
      calc
        _ = ∏ _j ∈ Finset.range m, (2 : ℝ) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [h (j+1) (Finset.mem_range.mp hj)]
          rcases hs 0 with a|a <;> norm_num [a]
        _ = _ := by simp
    rw [e, div_self (by positivity), sub_self]
  · rename_i h
    push Not at h
    obtain ⟨j,hj,hn⟩ := h
    cases j with
    | zero => exact (hn rfl).elim
    | succ j =>
      have e : 1 + s 0 * s (j+1) = 0 := by
        rcases hs 0 with a|a <;> rcases hs (j+1) with b|b <;> simp_all
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr (show j < m from hj)) e,
        zero_div, sub_zero]

end RiemannResearch.Analysis.FixedRankContour
