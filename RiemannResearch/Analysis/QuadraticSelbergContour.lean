/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergIntegral
import RiemannResearch.Analysis.QuadraticSelbergRectangle
import RiemannResearch.Analysis.QuadraticSelbergShift
import RiemannResearch.Analysis.QuadraticSelbergVertical
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergModes
import RiemannResearch.Analysis.QuadraticSelbergMain
import RiemannResearch.Analysis.QuadraticSelbergLocal
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Shift of the exact localized sum to the approaching line

For any fixed j with log X > 2, RH permits the shift to
1/2 + 1/log X. The horizontal limit is taken separately at each j.
This does not give a uniform tail estimate in j.
-/

noncomputable section
open MeasureTheory Filter
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

def center (X : ℝ) : ℝ :=
  2 * X * Real.log 2 * (Real.log X - Real.eulerMascheroniConstant + 3 * Real.log 2 / 2 - 1)

def abscissa (j : ℕ) : ℝ := 1 / 2 + 1 / scale j

def density (j : ℕ) (t : ℝ) : ℂ :=
  integrand (scale j) ((abscissa j : ℂ) + t * Complex.I) /
    (2 * (Real.pi : ℂ) * (Real.sqrt ((2 : ℝ) ^ j) * scale j : ℝ))

theorem scale_eq (j : ℕ) : scale j = Real.log ((2 : ℝ) ^ j) :=
  (Real.log_pow _ _).symm

theorem late : ∀ᶠ j : ℕ in atTop, 2 < scale j := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / Real.log 2))]
    with j hj
  exact (div_lt_iff₀ hl).mp hj

theorem abscissa_mem {j : ℕ} (hj : 2 < scale j) : 1 / 2 < abscissa j ∧ abscissa j < 1 := by
  have hp : 0 < scale j := by linarith
  have h : 1 / scale j < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hj
  unfold abscissa
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  · linarith

theorem density_integrable (rh : RiemannHypothesis) {j : ℕ} (hj : 2 < scale j) :
    Integrable (density j) :=
  (vertical_L1 rh (scale j) (abscissa_mem hj).1 (abscissa_mem hj).2).div_const _

theorem shifted (rh : RiemannHypothesis) (j : ℕ) {a : ℝ} (ha : 1 / 2 < a) (hb : a < 1) :
    ((∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (j + 1)),
      window ((2 : ℝ) ^ j) n * SelbergSharp.lambdaTwo n : ℝ) : ℂ) =
      (center ((2 : ℝ) ^ j) : ℂ) + (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, integrand (scale j) ((a : ℂ) + t * Complex.I) := by
  obtain ⟨B, _, hh⟩ := strip_log_bound rh (scale j) ha hb
  have hc : ∀ᶠ T : ℝ in atTop, RectangleIntegral' (integrand (scale j))
      ((a : ℂ) - T * Complex.I) (((2 : ℝ) : ℂ) + T * Complex.I) =
        (center ((2 : ℝ) ^ j) : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Complex.ofReal_ofNat, scale_eq]
    unfold integrand
    rw [rectangle rh _ ha hb hT, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    unfold center
    push_cast
    rfl
  have hr : Integrable (fun t : ℝ =>
      integrand (scale j) (((2 : ℝ) : ℂ) + t * Complex.I)) := by
    simpa only [Complex.ofReal_ofNat] using vertical_right_L1 rh (scale j)
  have h := Complex.mellin_vertical_eq_of_rectangle_of_log_sq_tail (f := integrand (scale j))
    (show a ≤ (2 : ℝ) by linarith) (vertical_L1 rh (scale j) ha hb) hr hh hc
  have hx := arithmetic_integral j
  dsimp only at hx
  rw [← scale_eq] at hx
  unfold rightLine at hx
  rw [Complex.ofReal_ofNat, hx, one_div, inv_mul_cancel_left₀ (by
    exact_mod_cast (show (2 : ℝ) * Real.pi ≠ 0 by positivity))] at h
  simpa only [one_div] using h

/-- The centered finite arithmetic statistic is exactly the integral of the
moving-line density. This equality requires only RH. -/
theorem residual_integral (rh : RiemannHypothesis) {j : ℕ} (hj : 2 < scale j) :
    (residual j : ℂ) = ∫ t : ℝ, density j t := by
  unfold density
  rw [integral_div]
  have h := shifted rh j (abscissa_mem hj).1 (abscissa_mem hj).2
  unfold residual
  dsimp only
  rw [Complex.ofReal_div, Complex.ofReal_sub, h]
  change ((center ((2 : ℝ) ^ j) : ℂ) + _ - (center ((2 : ℝ) ^ j) : ℂ)) /
    ((Real.sqrt ((2 : ℝ) ^ j) * Real.log ((2 : ℝ) ^ j) : ℝ) : ℂ) = _
  rw [add_sub_cancel_left, ← scale_eq, one_div, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.residual_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_integral

end RiemannResearch.Analysis.QuadraticSelbergWindow
