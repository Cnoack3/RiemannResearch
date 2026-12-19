import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Exact first and last selected sites in a parity product

Source: user discussion of alternating neighbour gaps. A product of
arbitrary scalar factors admits a pair expansion with the full interior
product retained, even when the test has holes.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.AlternatingGaps

/-- Telescope by the last chosen site. -/
theorem last_site (s : Finset ℝ) (w : ℝ → ℝ) :
    (∏ x ∈ s, w x) - 1 =
      ∑ y ∈ s, (w y - 1) * ∏ z ∈ s with z < y, w z := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have he : (insert a s).filter (· < a) = s := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact (lt_irrefl _ h).elim
        · exact hx
      · exact fun hx => ⟨Or.inr hx, ha _ hx⟩
    have hy (y : ℝ) (h : y ∈ s) :
        (insert a s).filter (· < y) = s.filter (· < y) := by
      rw [filter_insert, if_neg (ha y h).not_gt]
    rw [prod_insert hn, sum_insert hn, he,
      sum_congr rfl (g := fun y => (w y - 1) * ∏ z ∈ s with z < y, w z)
        (fun y h => by rw [hy y h]), ← ih]
    ring

/-- The opposite telescope exposes the first site. -/
theorem first_site (s : Finset ℝ) (w : ℝ → ℝ) :
    (∏ x ∈ s, w x) - 1 =
      ∑ x ∈ s, (w x - 1) * ∏ z ∈ s with x < z, w z := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have he : (insert a s).filter (a < ·) = s := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, h⟩
        · exact (lt_irrefl _ h).elim
        · exact hx
      · exact fun hx => ⟨Or.inr hx, ha _ hx⟩
    have hy (x : ℝ) (h : x ∈ s) :
        (insert a s).filter (x < ·) = s.filter (x < ·) := by
      rw [filter_insert, if_neg (ha x h).not_gt]
    rw [prod_insert hn, sum_insert hn, he,
      sum_congr rfl (g := fun x => (w x - 1) * ∏ z ∈ s with x < z, w z)
        (fun x h => by rw [hy x h]), ← ih]
    ring

def middle (s : Finset ℝ) (x y : ℝ) := s.filter fun z => x < z ∧ z < y

theorem endpoints (s : Finset ℝ) (w : ℝ → ℝ) :
    (∏ x ∈ s, w x) - 1 =
      (∑ x ∈ s, (w x - 1)) +
      ∑ x ∈ s, ∑ y ∈ s with x < y,
        (w x - 1) * (w y - 1) * ∏ z ∈ middle s x y, w z := by
  rw [first_site, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h := last_site (s.filter (x < ·)) w
  rw [show (∏ z ∈ s with x < z, w z) =
    1 + ∑ y ∈ s with x < y, (w y - 1) * ∏ z ∈ middle s x y, w z by
      rw [sub_eq_iff_eq_add.mp h, add_comm]
      simp only [filter_filter, middle]]
  simp only [mul_add, mul_one, mul_sum, mul_assoc]

end RiemannResearch.Analysis.AlternatingGaps
