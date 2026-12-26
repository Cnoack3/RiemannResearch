/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergLocal
import RiemannResearch.Analysis.QuadraticSelbergPoleIntegral
import RiemannResearch.Analysis.QuadraticSelbergIntegral
import RiemannResearch.Analysis.QuadraticSelbergMain
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

/-!
# The critical poles give the exact arithmetic coefficients

The local remainder and the full-line integral are evaluated separately.
The estimate on a neighborhood of a fixed zero is local in that zero.
-/

noncomputable section
open MeasureTheory Set Filter Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp ActualZeroOrdinate

def scale (j : ℕ) : ℝ := (j : ℝ) * Real.log 2

theorem scale_pos {j : ℕ} (hj : 0 < j) : 0 < scale j :=
  mul_pos (Nat.cast_pos.mpr hj) (Real.log_pos (by norm_num))

def mode (j : ℕ) (ρ : NontrivialZero) (t : ℝ) : ℂ :=
  (charge ρ : ℂ) * (Complex.exp (approach j t * scale j) /
    (approach j (t - ρ.val.im)) ^ 2) / (2 * Real.pi * scale j)

theorem local_error (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      Tendsto (fun j : ℕ => (∫ t in Icc (-r) r,
        ‖deriv (deriv riemannZeta) (ρ.val + approach j t) / riemannZeta (ρ.val + approach j t) *
          dyadicWeight (ρ.val + approach j t) - (charge ρ : ℂ) / (approach j t) ^ 2‖) /
        scale j) atTop (𝓝 0) := by
  have he : ρ.val = 1 / 2 + ρ.val.im * Complex.I := by
    apply Complex.ext
    · rw [RH_implies_on_line rh ρ.property]
      norm_num
    · norm_num
  have hd : dyadicWeight ρ.val = (multiplier ρ.val.im : ℂ) :=
    (congrArg dyadicWeight he).trans (weight_critical _)
  simpa only [hd, scale, charge, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_natCast] using weighted_second_local ρ.property (dyadicWeight_analytic ρ.val)

theorem integrable_mode {j : ℕ} (hj : 0 < j) (ρ : NontrivialZero) :
    Integrable (mode j ρ) := by
  change Integrable (fun t => mode j ρ t)
  simp only [mode, approach_eq]
  exact ((pole_integrable (one_div_pos.mpr (scale_pos hj)) (scale j) ρ.val.im).const_mul
    (charge ρ : ℂ)).div_const _

private theorem phase_eq (ρ : NontrivialZero) (j : ℕ) :
    Complex.exp ((ρ.val.im : ℂ) * Complex.I * scale j) =
      ((orbit ρ ^ j : Circle) : ℂ) := by
  rw [Circle.coe_pow, orbit, Circle.coe_exp, ← Complex.exp_nat_mul]
  unfold scale
  push_cast
  congr 1
  ring

theorem integral_mode {j : ℕ} (hj : 0 < j) (ρ : NontrivialZero) :
    (∫ t : ℝ, mode j ρ t).re = charge ρ * wave (orbit ρ) j := by
  have he : (∫ t : ℝ, mode j ρ t) =
      (charge ρ : ℂ) * ((orbit ρ ^ j : Circle) : ℂ) := by
    have hp : (scale j : ℂ) ≠ 0 := by exact_mod_cast (scale_pos hj).ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [mode, approach_eq]
    have hi := pole_integral (one_div_pos.mpr (scale_pos hj)) (scale_pos hj) ρ.val.im
    rw [phase_eq] at hi
    unfold scale at hi ⊢
    rw [integral_div, integral_const_mul, hi]
    unfold scale at hp
    field_simp
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.local_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms local_error

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.integral_mode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_mode

end RiemannResearch.Analysis.QuadraticSelbergWindow
