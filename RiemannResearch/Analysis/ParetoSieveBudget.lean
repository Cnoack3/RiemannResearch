/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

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

end RiemannResearch.Analysis.ParetoSieveBudget

/--
info: 'RiemannResearch.Analysis.ParetoSieveBudget.threeFactorShortfall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.Analysis.ParetoSieveBudget.threeFactorShortfall
