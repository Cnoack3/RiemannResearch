/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.MobiusHilbertCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial bounds for physical Möbius coefficient functionals

The existing private coefficient estimates in
`ParetoFirstSiteGramConductorTail.lean` are exposed here at the level of
the complete physical Hilbert space. Both the first-site application and
the finite-prefix Mellin estimates use this common bound.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto

/-- Each physical dual coefficient is the difference of two Möbius values. -/
theorem dualCoeff_abs_le_two (d j : ℕ) : |(dualCoeff d j : ℝ)| ≤ 2 := by
  have h (k : ℕ) :
      |(if k ∣ d then ArithmeticFunction.moebius (d / k) else 0 : ℤ)| ≤ 1 := by
    split_ifs
    · exact ArithmeticFunction.abs_moebius_le_one
    · norm_num
  have hi : |dualCoeff d j| ≤ (2 : ℤ) := by
    unfold dualCoeff
    exact (abs_sub _ _).trans (by linarith only [h j, h (j + 1)])
  exact_mod_cast hi

/-- A polynomial operator-norm bound in the full physical Hilbert norm.
This is the existing private coefficient-norm argument with the sign removed. -/
theorem mobiusDifferenceCLM_norm_le (d : ℕ) (hd : 0 < d) :
    ‖mobiusDifferenceCLM d‖ ≤ 2 * ((d : ℝ) + 1) ^ 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mobiusDifferenceCLM_norm_sq d hd]
  calc
    _ ≤ ∑ _j ∈ Finset.Icc 1 d, ((d : ℝ) + 1) ^ 2 * 4 := by
      apply Finset.sum_le_sum
      intro j hj
      have hle : (j : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hj).2
      have hprod : (j : ℝ) * (j + 1) ≤ ((d : ℝ) + 1) ^ 2 := by
        rw [sq]
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hs := pow_le_pow_left₀ (abs_nonneg _) (dualCoeff_abs_le_two d j) 2
      rw [sq_abs] at hs
      norm_num at hs
      exact mul_le_mul hprod hs (sq_nonneg _) (by positivity)
    _ = (d : ℝ) * (((d : ℝ) + 1) ^ 2 * 4) := by simp [Nat.card_Icc]
    _ ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) ^ 2 * 4) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (d : ℝ)]) (by positivity)
    _ = _ := by ring

end RiemannResearch.RH.Pareto
