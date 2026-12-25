import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width of a finite shared-sample test

Source: user-provided argument for the finite sample budget in the zeta
simplicity problem. The right endpoint of each cell is also the next left
endpoint. Its contribution depends on the change in squared trial weights.
These identities do not bound the analytic deficit at unbounded heights.
-/

open Finset

namespace RiemannResearch.Analysis.SharedKernelSamples

/-- Retain both endpoints, the signed cell slack and the overlap credit. -/
theorem width_balance (n : ℕ) (ε : ℝ) (u d z : ℕ → ℝ) :
    ε * (∑ i ∈ range n, d i * z i ^ 2) -
      (∑ i ∈ range n, |z (i + 1) ^ 2 - z i ^ 2| * u (i + 1)) -
      u 0 * z 0 ^ 2 + u n * z n ^ 2 =
    ∑ i ∈ range n, ((ε * d i - u i - u (i + 1)) * z i ^ 2 +
      (z i ^ 2 + z (i + 1) ^ 2 - |z (i + 1) ^ 2 - z i ^ 2|) * u (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    linear_combination ih

/-- An exact initial sample and a zero terminal weight remove both boundary
terms. No sign condition on the trial or analytic hypothesis is needed. -/
theorem width_budget (n : ℕ) (ε : ℝ) (u d z : ℕ → ℝ)
    (hu : u 0 = 0) (hz : z n = 0)
    (hw : ∀ i < n, 0 ≤ u (i + 1))
    (hb : ∀ i < n, u i + u (i + 1) ≤ ε * d i) :
    (∑ i ∈ range n, |z (i + 1) ^ 2 - z i ^ 2| * u (i + 1)) ≤
      ε * (∑ i ∈ range n, d i * z i ^ 2) := by
  have h := width_balance n ε u d z
  simp only [hu, hz, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero] at h
  rw [← sub_nonneg, h]
  refine sum_nonneg fun i hi => ?_
  have hi' := mem_range.mp hi
  refine add_nonneg (mul_nonneg ?_ (sq_nonneg _)) (mul_nonneg ?_ (hw i hi'))
  · linarith only [hb i hi']
  · apply sub_nonneg.mpr
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (z i), sq_nonneg (z (i + 1))]

/-- Separate shifts retain every interior signed jump and the final tail.
Source: ZS-02 paper-1114, finite summation only. -/
theorem signed_endpoint_tail (n : ℕ) (t T : ℕ → ℝ) (B : ℝ) :
    B * T (n + 1) - (∑ i ∈ range (n + 1), t i * (T i - T (i + 1))) =
      -t 0 * T 0 + (∑ i ∈ range n, (t i - t (i + 1)) * T (i + 1)) +
        (t n + B) * T (n + 1) := by
  induction n with
  | zero => simp [sum_range_succ] <;> ring
  | succ n ih =>
    simp only [sum_range_succ] at ih ⊢
    linear_combination ih

/-- Exact signed difference across a cell of the endpoint test. -/
theorem product_difference (a b c d : ℝ) :
    b * d - a * c = -(a - b) * d + a * (d - c) := by ring

/-- Variation bound when the two nonnegative factors move in opposite directions. -/
theorem product_variation (a b c d : ℝ)
    (hb : 0 ≤ b) (hba : b ≤ a) (hc : 0 ≤ c) (hcd : c ≤ d) :
    |b * d - a * c| ≤ (a - b) * d + a * (d - c) := by
  rw [product_difference, neg_mul, abs_le]
  have hu := mul_nonneg (sub_nonneg.mpr hba) (hc.trans hcd)
  have hv := mul_nonneg (hb.trans hba) (sub_nonneg.mpr hcd)
  constructor <;> linarith only [hu, hv]

end RiemannResearch.Analysis.SharedKernelSamples

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.width_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.width_balance

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.width_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.width_budget

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.signed_endpoint_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.signed_endpoint_tail

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.product_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.product_difference

/-- info: 'RiemannResearch.Analysis.SharedKernelSamples.product_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.SharedKernelSamples.product_variation
