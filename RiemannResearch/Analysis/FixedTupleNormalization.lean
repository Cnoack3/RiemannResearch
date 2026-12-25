import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RiemannResearch.Analysis.FixedTuple

theorem abs_weighted_sub_le {ι : Type*} [DecidableEq ι]
    (s bad : Finset ι) (f g : ι → ℝ) (M : ℝ)
    (hEq : ∀ i ∈ s, i ∉ bad → f i = g i)
    (hM : ∀ i ∈ s, i ∈ bad → |f i - g i| ≤ M) :
    |(∑ i ∈ s, f i) - ∑ i ∈ s, g i| ≤
      ((s.filter fun i => i ∈ bad).card : ℝ) * M := by
  have hsplit :
      (∑ i ∈ s, (f i - g i)) =
        ∑ i ∈ s.filter (fun i => i ∈ bad), (f i - g i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hb : i ∈ bad
    · simp [hb]
    · simp [hb, hEq i hi hb]
  rw [← Finset.sum_sub_distrib, hsplit]
  calc
    _ ≤ ∑ i ∈ s.filter (fun i => i ∈ bad), |f i - g i| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le (s.filter fun i => i ∈ bad) (fun i => f i - g i))
    _ ≤ ∑ _i ∈ s.filter (fun i => i ∈ bad), M := by
      apply Finset.sum_le_sum
      intro i hi
      exact hM i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ = _ := by simp [nsmul_eq_mul]

/-- info: 'RiemannResearch.Analysis.FixedTuple.abs_weighted_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_weighted_sub_le

theorem exponentWeight_sum_le (s : Finset ℕ) (D : ℕ → ℝ) (R : ℝ)
    (hpos : ∀ a ∈ s, 0 < (a : ℝ))
    (hD : ∀ a ∈ s, D a ≤ 1 + R / (a : ℝ)) :
    (∑ a ∈ s, D a / (a : ℝ)) ≤
      (∑ a ∈ s, 1 / (a : ℝ)) +
        R * (∑ a ∈ s, (1 / (a : ℝ)) ^ 2) := by
  calc
    _ ≤ ∑ a ∈ s, (1 + R / (a : ℝ)) / (a : ℝ) :=
      Finset.sum_le_sum fun a ha =>
        div_le_div_of_nonneg_right (hD a ha) (hpos a ha).le
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      ring

/-- info: 'RiemannResearch.Analysis.FixedTuple.exponentWeight_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exponentWeight_sum_le

end RiemannResearch.Analysis.FixedTuple
