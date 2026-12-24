import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Finite enclosure of a clipped moment

Source: user-provided argument for inverse sampling in the simplicity test.
The certified cell masses are `l`, the two weights are `u` and `v`, and `G`
is the total unused mass. The signed term `Y * G` is kept on both sides.
-/

open Finset

namespace RiemannResearch.Analysis.ClippedKernelSamples

/-- Exact difference between the mesh budget and the enclosure width. -/
theorem width_balance (n : ℕ) (l u v : ℕ → ℝ) (η Y G : ℝ) :
    η * (∑ i ∈ range n, l i) + Y * G -
      ((∑ i ∈ range n, u i * l i) + Y * G - ∑ i ∈ range n, v i * l i) =
    ∑ i ∈ range n, (η - (u i - v i)) * l i := by
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  ring

/-- A mesh cap suffices for the width bound, even with a signed mass term. -/
theorem width_le (n : ℕ) (l u v : ℕ → ℝ) (η Y G : ℝ)
    (hl : ∀ i ∈ range n, 0 ≤ l i) (hw : ∀ i ∈ range n, u i - v i ≤ η) :
    (∑ i ∈ range n, u i * l i) + Y * G - (∑ i ∈ range n, v i * l i) ≤
      η * (∑ i ∈ range n, l i) + Y * G := by
  apply sub_nonneg.mp
  rw [width_balance]
  exact sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr (hw i hi)) (hl i hi)

end RiemannResearch.Analysis.ClippedKernelSamples

/-- info: 'RiemannResearch.Analysis.ClippedKernelSamples.width_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelSamples.width_balance

/-- info: 'RiemannResearch.Analysis.ClippedKernelSamples.width_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelSamples.width_le
