import RiemannResearch.Analysis.HankelMobiusGrid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# The continuous signed Möbius energy

Source: user-provided argument, with the finite support and weights from
`HankelMobiusGrid`. The sum uses both orders of every distinct pair.
The kernel is defined at the origin as well. These identities are unconditional.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HankelWindow.MobiusGrid

/-- The sum of squares of the real and imaginary parts of the polynomial.
The sign of the imaginary part is immaterial. -/
def density (k : ℕ) (t : ℝ) : ℝ :=
  (∑ n ∈ support k, weight k n * Real.cos (t * Real.log n)) ^ 2 +
  (∑ n ∈ support k, weight k n * Real.sin (t * Real.log n)) ^ 2

def energy (H : ℝ) (k : ℕ) : ℝ := k * ∫ t in (0 : ℝ)..H, density k t

def kernel (H d : ℝ) : ℝ := if d = 0 then H else Real.sin (H*d) / d

def off (H : ℝ) (k : ℕ) : ℝ :=
  k * ∑ n ∈ support k, ∑ m ∈ (support k).erase n,
    weight k n * weight k m * kernel H (Real.log n - Real.log m)

theorem density_continuous (k : ℕ) : Continuous (density k) := by
  unfold density
  fun_prop

theorem energy_nonneg {H : ℝ} (hH : 0 ≤ H) (k : ℕ) : 0 ≤ energy H k := by
  apply mul_nonneg (Nat.cast_nonneg _)
  apply intervalIntegral.integral_nonneg hH
  intro t _
  unfold density
  positivity

theorem kernel_eq (H d : ℝ) :
    (∫ t in (0 : ℝ)..H, Real.cos (t*d)) = kernel H d := by
  by_cases hd : d = 0
  · simp [hd, kernel]
  rw [intervalIntegral.integral_comp_mul_right Real.cos hd, integral_cos]
  simp [kernel, hd, div_eq_mul_inv, mul_comm]

theorem kernel_log {k n m : ℕ} (H : ℝ) (hn : n ∈ support k)
    (hm : m ∈ (support k).erase n) :
    kernel H (Real.log n - Real.log m) =
      Real.sin (H * Real.log ((n : ℝ)/m)) / Real.log ((n : ℝ)/m) := by
  obtain ⟨hne,hm'⟩ := Finset.mem_erase.mp hm
  have hn0 : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1)
  have hm0 : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm').1)
  have hd : Real.log (n : ℝ) - Real.log m ≠ 0 := by
    intro he
    exact hne (Nat.cast_injective (R := ℝ) (Real.log_injOn_pos hm0 hn0 (sub_eq_zero.mp he).symm))
  rw [Real.log_div hn0.ne' hm0.ne', kernel, if_neg hd]

theorem density_exact (k : ℕ) (t : ℝ) :
    density k t = diag k + ∑ n ∈ support k, ∑ m ∈ (support k).erase n,
      weight k n * weight k m * Real.cos (t * (Real.log n - Real.log m)) := by
  unfold density diag
  rw [sq, sq, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase _ _ hn]
  congr 1
  · linear_combination (weight k n)^2 * Real.sin_sq_add_cos_sq (t * Real.log n)
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_sub, Real.cos_sub]
    ring

theorem energy_exact (H : ℝ) (k : ℕ) :
    energy H k = H * (k * diag k) + off H k := by
  unfold energy off
  simp_rw [density_exact]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_add, mul_left_comm (k : ℝ) H]
  · congr 2
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul, kernel_eq]
      · intro m _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro n _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact intervalIntegrable_const
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem off_lower {H : ℝ} (hH : 0 ≤ H) (k : ℕ) : -(H * (k * diag k)) ≤ off H k := by
  have h := energy_nonneg hH k
  rw [energy_exact] at h
  linarith

/-- info: 'RiemannResearch.Analysis.HankelWindow.MobiusGrid.energy_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_exact

end RiemannResearch.Analysis.HankelWindow.MobiusGrid
