import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two neighboring intervals with one trial value

Source: user-provided argument, ZS-02 paper-694. In the simplicity test
a and b are positive interval weights and x and y are weighted means.
The last term measures the cost of using a common trial on both intervals.
-/

namespace RiemannResearch.Analysis.KernelTrialVariance

/-- Exact split into displacement of the trial and dispersion of the means. -/
theorem split_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y u : ℝ) :
    a * (x - u) ^ 2 + b * (y - u) ^ 2 =
      (a + b) * (u - (a * x + b * y) / (a + b)) ^ 2 +
        a * b * (x - y) ^ 2 / (a + b) := by
  have h : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp
  ring

/-- Distinct means give a strictly positive lower bound independent of the trial. -/
theorem dispersion_floor {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : x ≠ y)
    (u : ℝ) :
    0 < a * b * (x - y) ^ 2 / (a + b) ∧
    a * b * (x - y) ^ 2 / (a + b) ≤ a * (x - u) ^ 2 + b * (y - u) ^ 2 := by
  constructor
  · exact div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
      (add_pos ha hb)
  · rw [split_square ha hb x y u]
    exact le_add_of_nonneg_left (mul_nonneg (add_pos ha hb).le (sq_nonneg _))

/-- The gain in a reciprocal-increment sum when one interval is split. -/
theorem refinement_gain {J K : ℝ} (hJ : 0 < J) (hK : 0 < K) (x y : ℝ) :
    x ^ 2 / J + y ^ 2 / K - (x + y) ^ 2 / (J + K) =
      (K * x - J * y) ^ 2 / (J * K * (J + K)) := by
  have h : J + K ≠ 0 := ne_of_gt (add_pos hJ hK)
  field_simp
  ring

/-- Dual trial error on a single cell. Source: ZS-02 paper-896. -/
theorem dual_cell {J : ℝ} (hJ : 0 < J) (x z : ℝ) :
    x ^ 2 / J - (2 * x * z - J * z ^ 2) = (x - J * z) ^ 2 / J := by
  field_simp
  ring

/-- The two cells charge the shared box only once, through the signed jump.
The outside endpoints remain explicit. Source: ZS-02 paper-896. -/
theorem dual_node {J K : ℝ} (hJ : 0 < J) (hK : 0 < K) (a x b z w l u : ℝ) :
    (x - a) ^ 2 / J + (b - x) ^ 2 / K -
      (2 * (b * w - a * z + min ((z - w) * l) ((z - w) * u)) -
        J * z ^ 2 - K * w ^ 2) =
    (x - a - J * z) ^ 2 / J + (b - x - K * w) ^ 2 / K +
      2 * ((z - w) * x - min ((z - w) * l) ((z - w) * u)) := by
  rw [← dual_cell hJ (x - a) z, ← dual_cell hK (b - x) w]
  ring

end RiemannResearch.Analysis.KernelTrialVariance

/-- info: 'RiemannResearch.Analysis.KernelTrialVariance.split_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.KernelTrialVariance.split_square

/-- info: 'RiemannResearch.Analysis.KernelTrialVariance.dispersion_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.KernelTrialVariance.dispersion_floor

/-- info: 'RiemannResearch.Analysis.KernelTrialVariance.refinement_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.KernelTrialVariance.refinement_gain

/-- info: 'RiemannResearch.Analysis.KernelTrialVariance.dual_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.KernelTrialVariance.dual_cell

/-- info: 'RiemannResearch.Analysis.KernelTrialVariance.dual_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.KernelTrialVariance.dual_node
