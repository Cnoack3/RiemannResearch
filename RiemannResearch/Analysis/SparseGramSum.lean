import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absolute Gram sums on a symmetric finite relation

On a symmetric relation of maximum degree d, the absolute Gram sum is at
most d times the diagonal energy. Loops are allowed and count once.
-/

open scoped BigOperators
namespace RiemannResearch.Analysis

theorem abs_gram_sum_le_degree {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (x : ι → E) (p : ι → ι → Prop)
    [DecidableRel p] (hsym : ∀ i j, p i j ↔ p j i) (d : ℕ)
    (hd : ∀ i ∈ s, (s.filter (p i)).card ≤ d) :
    (∑ i ∈ s, ∑ j ∈ s, if p i j then |inner ℝ (x i) (x j)| else 0) ≤
      (d:ℝ) * ∑ i ∈ s, ‖x i‖^2 := by
  let v := fun i j => if p i j then ‖x i‖^2 else 0
  have hpair (i j : ι) :
      (if p i j then |inner ℝ (x i) (x j)| else 0) ≤ (v i j + v j i)/2 := by
    by_cases h : p i j
    · have hh : |inner ℝ (x i) (x j)| ≤ ‖x i‖ * ‖x j‖ := by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (x i) (x j)
      simp only [v, h, (hsym i j).mp h, if_true]
      nlinarith only [hh, sq_nonneg (‖x i‖ - ‖x j‖)]
    · simp [v, h, mt (hsym i j).mpr h]
  have hsum (i : ι) : (∑ j ∈ s, v i j) = ((s.filter (p i)).card:ℝ) * ‖x i‖^2 := by
    simp only [v, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcomm : (∑ i ∈ s, ∑ j ∈ s, v j i) = ∑ i ∈ s, ∑ j ∈ s, v i j :=
    Finset.sum_comm
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (v i j + v j i)/2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = ((∑ i ∈ s, ∑ j ∈ s, v i j) + (∑ i ∈ s, ∑ j ∈ s, v j i))/2 := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ∑ i ∈ s, ∑ j ∈ s, v i j := by rw [hcomm]; ring
    _ ≤ ∑ i ∈ s, (d:ℝ) * ‖x i‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [hsum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd i hi) (sq_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

end RiemannResearch.Analysis
