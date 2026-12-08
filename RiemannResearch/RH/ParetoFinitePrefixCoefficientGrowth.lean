/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.MobiusCoefficientBounds
import RiemannResearch.RH.MobiusCoefficientStabilization
import RiemannResearch.RH.ComplexTailCoercivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Polynomial control of actual finite residue coefficients

Source: user-provided DPP Atlas paper argument,
https://chatgpt.com/space/page_fd7d258027408191ad7289cbddd922bd (sequence 95),
for the use of finite Möbius inversion in the legal Mellin tail estimate.

The exact coefficient identity precedes the bounds. These bounds are cubic
in the maximum conductor, rather than the sharper exponent in the paper.
They use the complete real and complex Pareto Hilbert norms and require no
bound on the inverse Gram condition number. The infinite-rank Mellin tail
and operator convergence statements are separate obligations.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.CoefficientStabilization

/-- Exact signed Möbius recovery of every actual finite-prefix coefficient. -/
theorem residuePrefix_coefficient_mobius (n : ℕ) (a : Fin n → ℝ) (i : Fin n) :
    a i = -(∑ d ∈ (i.val + 2).divisors,
      (ArithmeticFunction.moebius ((i.val + 2) / d) : ℝ) *
        (hilbertSequence (∑ j : Fin n, a j • residueAtom j.val) d -
         hilbertSequence (∑ j : Fin n, a j • residueAtom j.val) (d - 1))) := by
  simpa only [coefficientCLM, _root_.neg_apply, mobiusDifferenceCLM_apply,
    mobiusDifference] using (coefficient_finite_sum n a i).symm

/-- The actual coefficient functionals satisfy a uniform finite-prefix bound
on every vector of the full real Pareto Hilbert space. No span hypothesis. -/
theorem coefficientCLM_prefix_abs_sum_le (n : ℕ) (f : ThresholdHilbert) :
    (∑ i : Fin n, |coefficientCLM (i.val + 2) f|) ≤
      2 * (n : ℝ) * ((n : ℝ) + 2) ^ 2 * ‖f‖ := by
  have hterm (i : Fin n) : |coefficientCLM (i.val + 2) f| ≤
      2 * ((n : ℝ) + 2) ^ 2 * ‖f‖ := by
    have hk : (((i.val + 2 : ℕ) : ℝ) + 1) ≤ (n : ℝ) + 2 := by
      exact_mod_cast (show i.val + 2 + 1 ≤ n + 2 by omega)
    have hb : ‖mobiusDifferenceCLM (i.val + 2)‖ ≤
        2 * ((n : ℝ) + 2) ^ 2 := by
      refine (mobiusDifferenceCLM_norm_le _ (by omega)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hk 2) (by norm_num)
    change |-(mobiusDifferenceCLM (i.val + 2) f)| ≤ _
    rw [abs_neg]
    exact ((mobiusDifferenceCLM (i.val + 2)).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg f))
  calc
    _ ≤ ∑ _i : Fin n, 2 * ((n : ℝ) + 2) ^ 2 * ‖f‖ :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp [mul_assoc, mul_left_comm, mul_comm]

/-- A cubic bound for the genuine coefficients of any real finite residue sum.
The atoms are exactly g_2 through g_(n+1), with their complete physical norm. -/
theorem residuePrefix_coefficients_abs_sum_le (n : ℕ) (a : Fin n → ℝ) :
    (∑ i : Fin n, |a i|) ≤
      2 * (n : ℝ) * ((n : ℝ) + 2) ^ 2 *
        ‖∑ i : Fin n, a i • residueAtom i.val‖ := by
  simpa only [coefficient_finite_sum] using
    coefficientCLM_prefix_abs_sum_le n (∑ i : Fin n, a i • residueAtom i.val)

/-- Real and imaginary splitting in the repository's actual complex lp space. -/
theorem complexResiduePrefix_eq_parts (n : ℕ) (a : Fin n → ℂ) :
    (∑ i : Fin n, a i • realHilbertComplexify (residueAtom i.val)) =
      complexHilbertOfParts
        (∑ i : Fin n, (a i).re • residueAtom i.val)
        (∑ i : Fin n, (a i).im • residueAtom i.val) := by
  apply lp.ext
  funext k
  simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
    complexHilbertOfParts_apply, realHilbertComplexify_apply, smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- A cubic coefficient bound in the genuine complex Pareto Hilbert norm.
The factor two relative to the real bound comes from a coarse real/imag split. -/
theorem complexResiduePrefix_coefficients_norm_sum_le
    (n : ℕ) (a : Fin n → ℂ) :
    (∑ i : Fin n, ‖a i‖) ≤
      4 * (n : ℝ) * ((n : ℝ) + 2) ^ 2 *
        ‖∑ i : Fin n, a i • realHilbertComplexify (residueAtom i.val)‖ := by
  let f : ThresholdHilbert := ∑ i : Fin n, (a i).re • residueAtom i.val
  let g : ThresholdHilbert := ∑ i : Fin n, (a i).im • residueAtom i.val
  let z : ComplexThresholdHilbert :=
    ∑ i : Fin n, a i • realHilbertComplexify (residueAtom i.val)
  let C : ℝ := 2 * (n : ℝ) * ((n : ℝ) + 2) ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hz : ‖z‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
    dsimp only [z, f, g]
    rw [complexResiduePrefix_eq_parts, complexHilbertOfParts_norm_sq]
  have hf : ‖f‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [hz, sq_nonneg ‖g‖]
  have hg : ‖g‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith only [hz, sq_nonneg ‖f‖]
  have hr : (∑ i : Fin n, |(a i).re|) ≤ C * ‖f‖ := by
    simpa only [C, f] using
      residuePrefix_coefficients_abs_sum_le n (fun i => (a i).re)
  have hi : (∑ i : Fin n, |(a i).im|) ≤ C * ‖g‖ := by
    simpa only [C, g] using
      residuePrefix_coefficients_abs_sum_le n (fun i => (a i).im)
  have hparts (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := by
    calc
      ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by
        congr 1
        apply Complex.ext <;> simp
      _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = _ := by simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin n, (|(a i).re| + |(a i).im|) :=
      Finset.sum_le_sum (fun i _ => hparts (a i))
    _ = (∑ i : Fin n, |(a i).re|) + (∑ i : Fin n, |(a i).im|) :=
      Finset.sum_add_distrib
    _ ≤ C * ‖f‖ + C * ‖g‖ := add_le_add hr hi
    _ ≤ C * ‖z‖ + C * ‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_left hf hC) (mul_le_mul_of_nonneg_left hg hC)
    _ = _ := by dsimp only [C, z]; ring

end RiemannResearch.RH.Pareto.CoefficientStabilization
