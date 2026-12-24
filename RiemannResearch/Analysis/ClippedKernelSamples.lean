import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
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

/-- Exact slacks in the two centered bounds. Source: ZS-02 paper-819. -/
theorem centered_slacks (L Lp P X U q Y S C : ℝ) (hS : S = L - P - X - U) :
    S - (Lp - P - C - Y * (2 * Lp - q)) =
      (C - X) + (Y * (2 * L - q) - U) + (2 * Y - 1) * (Lp - L) ∧
    Lp - P + C - S = (Lp - L) + (C + X) + U := by
  rw [hS]
  constructor <;> ring

/-- An upper mass estimate alone suffices for both endpoints when Y ≥ 1/2. -/
theorem centered_enclosure (L Lp P X U K q Y S : ℝ)
    (hL : L ≤ Lp) (hY : 1 / 2 ≤ Y) (hK : 0 ≤ K)
    (hU : 0 ≤ U ∧ U ≤ Y * (2 * L - q)) (hX : X ^ 2 ≤ (2 * L - q) * K)
    (hS : S = L - P - X - U) :
    let C := Real.sqrt ((2 * Lp - q) * K)
    Lp - P - C - Y * (2 * Lp - q) ≤ S ∧ S ≤ Lp - P + C := by
  let C := Real.sqrt ((2 * Lp - q) * K)
  have hsq : X ^ 2 ≤ (2 * Lp - q) * K :=
    hX.trans (mul_le_mul_of_nonneg_right (by linarith) hK)
  have hab : |X| ≤ C := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  obtain ⟨hlo, hhi⟩ := abs_le.mp hab
  obtain ⟨ha, hb⟩ := centered_slacks L Lp P X U q Y S C hS
  constructor
  · apply sub_nonneg.mp
    rw [ha]
    exact add_nonneg (add_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hU.2))
      (mul_nonneg (by linarith) (sub_nonneg.mpr hL))
  · apply sub_nonneg.mp
    rw [hb]
    exact add_nonneg (add_nonneg (sub_nonneg.mpr hL) (by linarith)) hU.1

end RiemannResearch.Analysis.ClippedKernelSamples

/-- info: 'RiemannResearch.Analysis.ClippedKernelSamples.width_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelSamples.width_balance

/-- info: 'RiemannResearch.Analysis.ClippedKernelSamples.width_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelSamples.width_le

/-- info: 'RiemannResearch.Analysis.ClippedKernelSamples.centered_slacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelSamples.centered_slacks

/-- info: 'RiemannResearch.Analysis.ClippedKernelSamples.centered_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ClippedKernelSamples.centered_enclosure
