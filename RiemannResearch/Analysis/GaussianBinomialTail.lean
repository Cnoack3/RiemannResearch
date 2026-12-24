/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Real tail of the binomial multiplier for Gaussian moment tests

Mixed Research Program ZS-05, paper-278. Used for the signed moment
approximations of papers 249 and 280. This only controls the real tail.
-/
open Finset
namespace PrimeAiryZS05

/-- A uniform upper bound on the discarded half, including the central term. -/
theorem binomial_tail (n : ℕ) (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 3 / 7) :
    (∑ j ∈ (range (4*n+1)).filter (fun j => 2*n ≤ j),
      y^j * (1-y)^(4*n-j) * ((4*n).choose j : ℝ)) ≤ (48/49 : ℝ)^(2*n) := by
  have hp : 0 ≤ 1-y := by linarith
  have hm : y ≤ 1-y := by linarith
  have hq : y*(1-y) ≤ 12/49 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 4/7-y by linarith)]
  have hmon : ∀ j ∈ (range (4*n+1)).filter (fun j => 2*n ≤ j),
      y^j * (1-y)^(4*n-j) ≤ (12/49 : ℝ)^(2*n) := by
    intro j hj
    obtain ⟨h, hj⟩ := mem_filter.mp hj
    have hj' := mem_range.mp h
    calc
      _ = y^(2*n) * y^(j-2*n) * (1-y)^(4*n-j) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      _ ≤ y^(2*n) * (1-y)^(j-2*n) * (1-y)^(4*n-j) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hm _) (by positivity))
          (by positivity)
      _ = (y*(1-y))^(2*n) := by
        rw [mul_assoc, ← pow_add, show j-2*n+(4*n-j) = 2*n by omega, mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hq _
  calc
    _ ≤ ∑ j ∈ (range (4*n+1)).filter (fun j => 2*n ≤ j),
        (12/49 : ℝ)^(2*n) * ((4*n).choose j : ℝ) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hmon j hj) (by positivity)
    _ ≤ ∑ j ∈ range (4*n+1), (12/49 : ℝ)^(2*n) * ((4*n).choose j : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = (12/49 : ℝ)^(2*n) * 2^(4*n) := by
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast Nat.sum_range_choose (4*n)
    _ = _ := by
      rw [show 4*n = 2*(2*n) by omega, pow_mul (2 : ℝ) 2, ← mul_pow]
      norm_num

end PrimeAiryZS05
