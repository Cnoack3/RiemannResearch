/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GaussianZeroExcess
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.WeightedHorizontalMultiplicity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic loss for omitted copies

Source: Mixed Research Program, ZS-05, paper-219 (comparison of shifts 1 and 4)
and paper-253 (scalar exponential tangent). We only bound the finite Gaussian
excess. No smallness of the missing-copy loss is inferred.
-/

noncomputable section
open Zeta23
open scoped BigOperators

namespace PrimeAiryZS05

/-- The comparison for one ordinate, with y its squared height. -/
theorem heat_atom {y m M : ℝ} (hy : 0 ≤ y) (hm : 1 ≤ m) (hb : m ≤ M * (1+y)) :
    6 * Real.exp 1 * m * (m-1) * Real.exp (-y) ≤
      32 * M * (m-1) * Real.log (1 + 3/(1+y)) := by
  have hp : 0 < 1+y := by linarith
  have hM : 0 ≤ M := by
    by_contra! h
    linarith [mul_neg_of_neg_of_pos h hp]
  have hd : 0 ≤ m-1 := by linarith
  have ht : 1+y ≤ 2 * Real.exp ((y-1)/2) := by
    linarith [Real.add_one_le_exp ((y-1)/2)]
  have hs : (1+y)^2 ≤ 4 * Real.exp (y-1) := by
    have h := pow_le_pow_left₀ hp.le ht 2
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
      show (y-1)/2+(y-1)/2 = y-1 by ring] at h
    linarith
  have he : (1+y)^2 * Real.exp (1-y) ≤ 4 := by
    have h := mul_le_mul_of_nonneg_right hs (Real.exp_pos (1-y)).le
    rwa [mul_assoc, ← Real.exp_add, show y-1+(1-y) = 0 by ring,
      Real.exp_zero, mul_one] at h
  have hl : 3/4 ≤ (1+y) * Real.log (1+3/(1+y)) := by
    have hq : 0 < 1+3/(1+y) := by positivity
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at hi
    have hr : (1+3/(1+y))⁻¹ = (1+y)/(4+y) := by
      have h4 : 0 < 4+y := by linarith
      field_simp <;> ring
    rw [hr] at hi
    have hlow : 3/(4+y) ≤ Real.log (1+3/(1+y)) := by
      have hsum : (1+y)/(4+y) + 3/(4+y) = 1 := by
        rw [← add_div, show 1+y+3 = 4+y by ring, div_self (by linarith : 4+y ≠ 0)]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hp.le)
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 4+y)]
    linarith
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = 6 * (m-1) * Real.exp (1-y) * (1+y) * m := by
      rw [sub_eq_add_neg (1 : ℝ) y, Real.exp_add]
      ring
    _ ≤ 6 * (m-1) * Real.exp (1-y) * (1+y) * (M * (1+y)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 6 * M * (m-1) * ((1+y)^2 * Real.exp (1-y)) := by ring
    _ ≤ 6 * M * (m-1) * 4 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = 32 * M * (m-1) * (3/4) := by ring
    _ ≤ 32 * M * (m-1) * ((1+y) * Real.log (1+3/(1+y))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

end PrimeAiryZS05

namespace RiemannResearch.Analysis.WeightedHorizontalMultiplicity
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- Each ordinate contributes once per extra analytic copy. -/
def logLoss (H : ℝ) : ℝ :=
  ∑ x ∈ actualOrdinateSupport H,
    ((actualOrdinateMultiplicity H x - 1 : ℕ) : ℝ) * Real.log (1 + 3/(1+x^2))

/-- Unnormalized comparison, uniform in the cutoff for a common mass bound. -/
theorem heat_le_logLoss (H M : ℝ)
    (hb : ∀ x ∈ actualOrdinateSupport H,
      (actualOrdinateMultiplicity H x : ℝ) ≤ M * (1+x^2)) :
    3 * Real.exp 1 * (heatSquare 1 H - heatPeak 2 H) ≤ 32 * M * logLoss H := by
  rw [show (2 : ℝ) = 2 * 1 by ring, heat_exact, defect_eq_sum]
  simp only [logLoss, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h := hb x hx
  rw [amplitude, pow_two (Real.exp _), ← Real.exp_add,
    show -1 * x^2 / 2 + -1 * x^2 / 2 = -(x^2) by ring]
  cases hm : actualOrdinateMultiplicity H x with
  | zero => simp
  | succ k =>
    rw [hm] at h
    have ha := PrimeAiryZS05.heat_atom (sq_nonneg x)
      (show (1 : ℝ) ≤ (↑(k+1 : ℕ) : ℝ) by
        rw [Nat.cast_add, Nat.cast_one]
        linarith [Nat.cast_nonneg (α := ℝ) k]) h
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one] at ha ⊢
    linarith only [ha]

end RiemannResearch.Analysis.WeightedHorizontalMultiplicity
