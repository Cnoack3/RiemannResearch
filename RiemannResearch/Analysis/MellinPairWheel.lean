import RiemannResearch.Analysis.MellinLocalFactors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Two-sided inclusion-exclusion on the wheel

A prime chosen on both sides must divide the shift two. Its second
occurrence contributes a sign with no additional density cost. Every
other prime included at either endpoint contributes minus its reciprocal.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.CompositeMellinTransfer
open RiemannResearch.Analysis.MellinLocalFactors

def pairWeight (A B : Finset ℕ) : ℝ :=
  (∏ p ∈ A, (-1 : ℝ) / p) *
    ∏ p ∈ B, (if p ∈ A then (if p = 2 then (-1 : ℝ) else 0) else (-1 : ℝ) / p)

theorem pairWeight_bound (A B : Finset ℕ) :
    |pairWeight A B| ≤ (∏ p ∈ A, (2:ℝ)/p) * ∏ p ∈ B, (2:ℝ)/p := by
  have h (p : ℕ) : |(-1 : ℝ) / p| ≤ 2 / (p : ℝ) := by
    rw [abs_div, abs_neg, abs_one, abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  unfold pairWeight
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  refine mul_le_mul (prod_le_prod (fun _ _ => abs_nonneg _) (fun p _ => h p)) ?_
    (prod_nonneg fun _ _ => abs_nonneg _) (prod_nonneg fun _ _ => by positivity)
  refine prod_le_prod (fun _ _ => abs_nonneg _) (fun p _ => ?_)
  split
  · split
    · subst p
      norm_num
    · rw [abs_zero]
      positivity
  · exact h p

/-- Incompatible residue classes have zero coefficient. -/
theorem pairWeight_obstruction {A B : Finset ℕ} {p : ℕ}
    (ha : p ∈ A) (hb : p ∈ B) (hne : p ≠ 2) : pairWeight A B = 0 := by
  unfold pairWeight
  exact mul_eq_zero_of_right _ (prod_eq_zero hb (by simp [ha, hne]))

/-- On compatible supports the denominator counts a common factor only once. -/
theorem pairWeight_compatible (A B : Finset ℕ) (h : ∀ p ∈ A ∩ B, p = 2) :
    pairWeight A B =
      (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card / (∏ p ∈ A ∪ B, (p : ℝ)) := by
  let k (p : ℕ) : ℝ := if p ∈ A then 1 else p
  have hk : (∏ p ∈ B, k p) = ∏ p ∈ B \ A, (p : ℝ) := by
    calc
      _ = ∏ p ∈ B \ A, k p := by
        symm
        refine prod_subset sdiff_subset (fun p hp nh => ?_)
        have hm : p ∈ A := Classical.byContradiction fun hn => nh (mem_sdiff.mpr ⟨hp,hn⟩)
        simp [k,hm]
      _ = _ := prod_congr rfl fun p hp => by simp [k,(mem_sdiff.mp hp).2]
  have hu : (∏ p ∈ A ∪ B, (p : ℝ)) = (∏ p ∈ A, (p : ℝ)) * ∏ p ∈ B \ A, (p : ℝ) := by
    have ha : A ∪ B = A ∪ (B \ A) := by
      ext p
      simp only [mem_union,mem_sdiff]
      tauto
    rw [ha,prod_union (disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx))]
  calc
    _ = (∏ p ∈ A, (-1 : ℝ) / p) * ∏ p ∈ B, (-1 : ℝ) / k p := by
      unfold pairWeight
      congr 1
      refine prod_congr rfl fun p hp => ?_
      by_cases hm : p ∈ A
      · rw [if_pos hm, if_pos (h p (mem_inter.mpr ⟨hm,hp⟩))]
        simp [k, hm]
      · simp [k,hm]
    _ = _ := by
      rw [prod_div_distrib,prod_div_distrib,prod_const,prod_const,hk,hu,div_mul_div_comm]

theorem pairWeight_sum {P : Finset ℕ} (h₂ : 2 ∈ P) :
    (∑ A ∈ P.powerset, ∑ B ∈ P.powerset, pairWeight A B) = V₂ P := by
  let f (p : ℕ) : ℝ := (-1 : ℝ) / p * (1 + if p = 2 then (-1 : ℝ) else 0)
  let g (p : ℕ) : ℝ := 1 + (-1 : ℝ) / p
  calc
    _ = ∑ A ∈ P.powerset, (∏ p ∈ A, f p) * ∏ p ∈ P \ A, g p := by
      refine sum_congr rfl fun A hA => ?_
      let u (p : ℕ) : ℝ := 1 + if p ∈ A then (if p = 2 then (-1 : ℝ) else 0)
        else (-1 : ℝ) / p
      unfold pairWeight
      rw [← mul_sum, ← prod_one_add]
      have hu : (∏ p ∈ P, u p) = (∏ p ∈ A, u p) * ∏ p ∈ P \ A, g p := by
        rw [← prod_sdiff (mem_powerset.mp hA), mul_comm]
        congr 1
        exact prod_congr rfl fun p hp => by simp [u, g, (mem_sdiff.mp hp).2]
      rw [hu, ← mul_assoc, ← prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun p hp => by simp [u, f, hp]
    _ = ∏ p ∈ P, (f p + g p) := (prod_add f g P).symm
    _ = V₂ P := by
      rw [← Finset.mul_prod_erase P (fun p => f p + g p) h₂, V₂]
      congr 1
      · norm_num [f,g]
      · refine prod_congr rfl fun p hp => ?_
        simp only [f, g, MellinLocalFactors.pair, if_neg (mem_erase.mp hp).1]
        ring

end RiemannResearch.Analysis.CompositeMellinTransfer
