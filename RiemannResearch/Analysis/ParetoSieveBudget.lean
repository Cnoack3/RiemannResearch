/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Comparison of shift-two sieve coefficients

The arithmetic argument compares a three-prime cofactor charge with a
credit for tagged five-prime starts. The scalar comparison below leaves the
simplex and sieve estimates for the three coefficients as explicit hypotheses.
-/

namespace RiemannResearch.Analysis.ParetoSieveBudget

/-- At cutoff `h`, the scaled charge `h * b * j` exceeds the scaled credit `c`. -/
theorem threeFactorShortfall {h b j c : ℝ}
    (hl : 1 / 5 ≤ h) (hu : h ≤ 1 / 4)
    (hb : 56 / 45 ≤ b) (hj : 27 / 12 * (1 - 3 * h)^2 ≤ j)
    (hc : c ≤ (6 / 5) * (207 / 6080)) :
    11 / 3800 ≤ h * b * j - c := by
  have hh : 0 ≤ h := by linarith
  have hq : 9*h^2 - 15/4*h + 1/16 ≤ 0 := by
    nlinarith [mul_nonneg hh (sub_nonneg.mpr hu)]
  have ht : 1 / 64 ≤ h * (1 - 3*h)^2 := by
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) hq]
  have j0 : 0 ≤ j := by nlinarith [sq_nonneg (1 - 3*h)]
  have ha := mul_nonneg (mul_nonneg hh (sub_nonneg.mpr hb)) j0
  have hd := mul_nonneg hh (sub_nonneg.mpr hj)
  nlinarith only [ha, hd, ht, hc]

/-- Minimum product on the cofactor exponent triangle with lower cutoff `b`. -/
theorem cofactor_product_lower {b x y z : ℝ} (hb : 0 ≤ b)
    (hx : b ≤ x) (hy : b ≤ y) (hz : b ≤ z) (hs : x + y + z = 1) :
    b^2 * (1 - 2*b) ≤ x*y*z := by
  have hxy := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have hrest : 0 ≤ x + y - 2*b := by linarith
  calc
    b^2 * (1 - 2*b) = b^2 * (x+y+z-2*b) := by rw [hs]
    _ ≤ x*y*z := by
      nlinarith only [mul_nonneg hxy (hb.trans hz),
        mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hz)) hrest]

/-- Rational lower credit per panel of width 1/800 at cutoff 5/24. -/
def panelCredit (i : ℚ) : ℚ :=
  let u := (200+i)/800
  let h : ℚ := 5/24
  let s := (7/12-u)/(h*(1-u))
  let startingMass : ℚ := 199877/11796480
  let fourFactorCharge : ℚ := (82079/50000)*(32/3375)*(77/85)
  ((startingMass*8/h)*(s-2)/s^2-fourFactorCharge)*(2500/481)/800

/-- Eight right rectangles pay the three-factor charge with cutoff 21/64. -/
theorem balancedCofactor_budget :
    (149/2000000 : ℚ) <
      panelCredit 1 + panelCredit 2 + panelCredit 3 + panelCredit 4 +
      panelCredit 5 + panelCredit 6 + panelCredit 7 + panelCredit 8 -
      (82079/50000)*(2/37)*(1-3*(21/64))^2 /
        (12*(21/64)^2*(1-2*(21/64))) := by
  norm_num [panelCredit]

/--
info: 'RiemannResearch.Analysis.ParetoSieveBudget.cofactor_product_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofactor_product_lower

#print axioms balancedCofactor_budget

end RiemannResearch.Analysis.ParetoSieveBudget

/--
info: 'RiemannResearch.Analysis.ParetoSieveBudget.threeFactorShortfall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ParetoSieveBudget.threeFactorShortfall
