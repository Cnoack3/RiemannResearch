/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.XiLogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The reciprocal weight of the critical ordinates

The paired endpoint identity of `ActualZeroReciprocalConstant` counts
analytic multiplicity, retaining both ordinate signs. RH identifies its
complex denominator with the real denominator 1/4 + γ² used in the
localized second von Mangoldt expansion.
-/

noncomputable section
open Zeta23
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open ActualZeroReciprocalConstant

/-- The all-sign reciprocal sum, with multiplicity, including its exact
constant before numerical majorization. -/
theorem reciprocal_identity (rh : RiemannHypothesis) :
    HasSum (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) / (1 / 4 + ρ.val.im ^ 2)) reciprocalConstant := by
  have h := Complex.hasSum_re paired_reciprocal_summable.hasSum
  rw [paired_reciprocal_tsum, Complex.ofReal_re] at h
  change HasSum (fun ρ : NontrivialZero =>
    ((zeroMult ρ.val : ℂ) / (ρ.val * (1 - ρ.val))).re) reciprocalConstant at h
  have he (ρ : NontrivialZero) :
      ((zeroMult ρ.val : ℂ) / (ρ.val * (1 - ρ.val))).re =
        (zeroMult ρ.val : ℝ) / (1 / 4 + ρ.val.im ^ 2) := by
    have hz : ρ.val * (1 - ρ.val) = ((1 / 4 + ρ.val.im ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [pow_two, Complex.mul_re, Complex.mul_im, RH_implies_on_line rh ρ.property] <;> ring
    rw [hz, Complex.div_ofReal_re, Complex.natCast_re]
  simpa only [he] using h

/-- A rational envelope for the reciprocal mass. -/
theorem reciprocal_bound (rh : RiemannHypothesis) :
    ∃ D : ℝ, D ≤ 231 / 5000 ∧ HasSum (fun ρ : NontrivialZero =>
      (zeroMult ρ.val : ℝ) / (1 / 4 + ρ.val.im ^ 2)) D :=
  ⟨reciprocalConstant, reciprocalConstant_lt_231_div_5000.le, reciprocal_identity rh⟩

/-- The frequency log 2 stays in the first positive sine interval
on amplitudes between zero and four. -/
theorem four_log_two_lt_pi : 4 * Real.log 2 < Real.pi := by
  linarith only [Real.log_two_lt_d9, Real.pi_gt_d6]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.reciprocal_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_identity

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.reciprocal_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_bound

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.four_log_two_lt_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_log_two_lt_pi

end RiemannResearch.Analysis.QuadraticSelbergWindow
