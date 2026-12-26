/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergWindow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# The exact two-sided Mellin weight of the localized Selberg sum

Here the Mellin variable is s, so the center is 1/2. Integration is
in the log ratio u = log(n/X). Both triangular pieces include their
common midpoint, with zero weight at the two outer endpoints.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

def dyadicMellin (s : ℂ) : ℂ :=
  ∫ u in (-Real.log 2)..Real.log 2,
    (window 1 (Real.exp u) : ℂ) * Complex.exp (s * u)

private theorem left_piece {u : ℝ} (h : u ∈ Icc (-Real.log 2) 0) :
    window 1 (Real.exp u) = 2 - Real.exp (-u) := by
  have h₁ : 1 ≤ Real.exp (-u) := Real.one_le_exp_iff.mpr (neg_nonneg.mpr h.2)
  have h₂ : Real.exp (-u) ≤ 2 :=
    (Real.exp_le_exp.mpr (show -u ≤ Real.log 2 by linarith [h.1])).trans_eq
      (Real.exp_log (by norm_num))
  unfold window
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg, one_mul,
    min_eq_left (by linarith), max_eq_right (by linarith)]

private theorem right_piece {u : ℝ} (h : u ∈ Icc 0 (Real.log 2)) :
    window 1 (Real.exp u) = 2 * Real.exp (-u) - 1 := by
  have h₁ : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.1)
  have h₂ : (1 : ℝ) / 2 ≤ Real.exp (-u) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _)
      ((Real.exp_le_exp.mpr h.2).trans_eq (Real.exp_log (by norm_num)))
  unfold window
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg, one_mul,
    min_eq_right (by linarith), max_eq_right (by linarith), mul_one]

private theorem exp_shift (s : ℂ) (u : ℝ) :
    (Real.exp (-u) : ℂ) * Complex.exp (s * u) = Complex.exp ((s - 1) * u) := by
  rw [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
  congr 1
  ring

private theorem pieces (s : ℂ) :
    dyadicMellin s =
      (2 * (∫ u in (-Real.log 2)..0, Complex.exp (s * u)) -
        (∫ u in (-Real.log 2)..0, Complex.exp ((s - 1) * u))) +
      (2 * (∫ u in (0 : ℝ)..Real.log 2, Complex.exp ((s - 1) * u)) -
        (∫ u in (0 : ℝ)..Real.log 2, Complex.exp (s * u))) := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hw : Continuous (fun u : ℝ => (window 1 (Real.exp u) : ℂ) * Complex.exp (s * u)) := by
    unfold window
    fun_prop (disch := intro x; exact (Real.exp_pos x).ne')
  have hi (z : ℂ) (a b : ℝ) : IntervalIntegrable (fun u : ℝ => Complex.exp (z * u)) volume a b :=
    (by fun_prop : Continuous (fun u : ℝ => Complex.exp (z * u))).intervalIntegrable a b
  unfold dyadicMellin
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable (-Real.log 2) 0)
    (hw.intervalIntegrable 0 (Real.log 2))]
  congr 1
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hi s _ _).const_mul 2) (hi (s - 1) _ _)]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (neg_nonpos.mpr hl)] at hu
    dsimp only
    rw [left_piece hu, Complex.ofReal_sub, sub_mul, exp_shift]
    norm_num
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hi (s - 1) _ _).const_mul 2) (hi s _ _)]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hl] at hu
    dsimp only
    rw [right_piece hu, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc, exp_shift]
    norm_num

/-- Exact transform with both outer edges retained. -/
theorem dyadicMellin_eq {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    dyadicMellin s = (3 - Complex.exp (s * Real.log 2) -
      Complex.exp ((1 - s) * Real.log 2)) / (s * (1 - s)) := by
  have h₂ : Complex.exp (Real.log 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have h₃ : s - 1 ≠ 0 := sub_ne_zero.mpr h₁
  rw [pieces, integral_exp_mul_complex h₀, integral_exp_mul_complex h₃,
    integral_exp_mul_complex h₃, integral_exp_mul_complex h₀]
  simp only [Complex.ofReal_zero, Complex.ofReal_neg, mul_zero, Complex.exp_zero]
  rw [show (s - 1) * -(Real.log 2 : ℂ) = (1 - s) * Real.log 2 by ring,
    show (s - 1) * (Real.log 2 : ℂ) = s * Real.log 2 - Real.log 2 by ring,
    show s * -(Real.log 2 : ℂ) = (1 - s) * Real.log 2 - Real.log 2 by ring,
    Complex.exp_sub, Complex.exp_sub, h₂]
  have h₄ : 1 - s ≠ 0 := sub_ne_zero.mpr h₁.symm
  field_simp
  ring

private theorem half_exp :
    Complex.exp ((1 : ℂ) / 2 * Real.log 2) = (Real.sqrt 2 : ℂ) := by
  have he : Real.exp (1 / 2 * Real.log 2) = Real.sqrt 2 := by
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num), sq, ← Real.exp_add, show (1 : ℝ) / 2 * Real.log 2 +
      1 / 2 * Real.log 2 = Real.log 2 by ring, Real.exp_log (by norm_num)]
  rw [← he, Complex.ofReal_exp]
  push_cast
  rfl

/-- On the critical line this is exactly the real multiplier in charge. -/
theorem dyadicMellin_critical (t : ℝ) :
    dyadicMellin (1 / 2 + t * Complex.I) = (multiplier t : ℂ) := by
  have h₀ : (1 : ℂ) / 2 + t * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have h₁ : (1 : ℂ) / 2 + t * Complex.I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hd : (1 / 2 + t * Complex.I) * (1 - (1 / 2 + t * Complex.I)) =
      1 / 4 + (t : ℂ) ^ 2 := by
    linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
  rw [dyadicMellin_eq h₀ h₁, hd, show 1 - ((1 : ℂ) / 2 + t * Complex.I) =
    1 / 2 - t * Complex.I by ring, add_mul, sub_mul, Complex.exp_add, Complex.exp_sub,
    half_exp, div_eq_mul_inv (↑(Real.sqrt 2) : ℂ), ← Complex.exp_neg]
  unfold multiplier
  push_cast
  rw [Complex.cos]
  congr 1
  rw [show (t : ℂ) * Complex.I * Real.log 2 = t * (Real.log 2 : ℂ) * Complex.I by ring]
  ring

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.dyadicMellin_critical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicMellin_critical

end RiemannResearch.Analysis.QuadraticSelbergWindow
