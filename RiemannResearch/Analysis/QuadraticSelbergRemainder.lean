/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergDeflation
import RiemannResearch.Analysis.QuadraticSelbergCompact
import RiemannResearch.Analysis.QuadraticSelbergContour
import RiemannResearch.Analysis.QuadraticSelbergModes
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergIntegral
import RiemannResearch.Analysis.QuadraticSelbergLocal
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Exact remainder and convergence on compact intervals

The multiplier left after subtracting a finite family of quadratic
poles has constant absolute value on each vertical line. A compact
cover then suffices for the remaining simple poles.
-/

noncomputable section
open MeasureTheory Set Filter Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open ActualZeroOrdinate SelbergSharp

def difference (S : Finset NontrivialZero) (j : ℕ) (t : ℝ) : ℂ :=
  density j t - ∑ ρ ∈ S, mode j ρ t

theorem modes_integrable (S : Finset NontrivialZero) {j : ℕ} (hj : 0 < j) :
    Integrable (fun t => ∑ ρ ∈ S, mode j ρ t) :=
  integrable_finsetSum _ (fun ρ _ => integrable_mode hj ρ)

theorem residual_exact (rh : RiemannHypothesis) (S : Finset NontrivialZero)
    {j : ℕ} (hj : 2 < scale j) (hj' : 0 < j) :
    residual j - ∑ ρ ∈ S, charge ρ * wave (orbit ρ) j =
      (∫ t, difference S j t).re := by
  unfold difference
  rw [integral_sub (density_integrable rh hj) (modes_integrable S hj'),
    ← residual_integral rh hj, integral_finsetSum S (fun ρ _ => integrable_mode hj' ρ),
    Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
  simp_rw [integral_mode hj']

private theorem density_rewrite (j : ℕ) (t : ℝ) :
    density j t = (Complex.exp (approach j t * scale j) / (2 * Real.pi * scale j)) *
      (deriv (deriv riemannZeta) (1 / 2 + approach j t) / riemannZeta (1 / 2 + approach j t) *
        dyadicWeight (1 / 2 + approach j t)) := by
  have hs : (abscissa j : ℂ) + t * Complex.I = 1 / 2 + approach j t := by
    rw [approach_eq]
    unfold abscissa scale
    push_cast
    ring
  have he : Complex.exp ((1 : ℂ) / 2 * scale j) = (Real.sqrt ((2 : ℝ) ^ j) : ℂ) := by
    rw [scale_eq, one_div, inv_mul_eq_div, ← Complex.ofReal_ofNat (n := 2),
      ← Complex.ofReal_div, ← Complex.ofReal_exp, Real.exp_half, Real.exp_log (by positivity)]
  unfold density integrand
  rw [hs, add_mul, Complex.exp_add, he, Complex.ofReal_mul]
  have h : (Real.sqrt ((2 : ℝ) ^ j) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt ((2 : ℝ) ^ j) ≠ 0 by positivity)
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

theorem norm_difference (rh : RiemannHypothesis) (S : Finset NontrivialZero)
    {j : ℕ} (hj : 0 < j) (t : ℝ) :
    ‖difference S j t‖ = Real.exp 1 / (2 * Real.pi) *
      (‖deflated S (1 / 2 + approach j t)‖ / scale j) := by
  have hd (ρ : NontrivialZero) :
      1 / 2 + approach j t - ρ.val = approach j (t - ρ.val.im) := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.add_re, RH_implies_on_line rh ρ.property, approach_re,
        approach_re]
      norm_num
    · simp [approach_im]
  have h : difference S j t =
      Complex.exp (approach j t * scale j) / (2 * Real.pi * scale j) *
        deflated S (1 / 2 + approach j t) := by
    rw [difference, density_rewrite, deflated, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hd, mode]
    ring
  have he : (approach j t * scale j).re = 1 := by
    rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re, approach_re]
    exact one_div_mul_cancel (scale_pos hj).ne'
  rw [h, norm_mul, norm_div, Complex.norm_exp, he, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (scale_pos hj), abs_of_pos Real.pi_pos]
  norm_num
  ring

theorem compact_error (rh : RiemannHypothesis) (U : ℝ) :
    ∀ᶠ S : Finset NontrivialZero in atTop,
      Tendsto (fun j => ∫ t in Icc (-U) U, ‖difference S j t‖) atTop (𝓝 0) := by
  filter_upwards [deflated_local rh U] with S hS
  apply compact_vanish isCompact_Icc
  · filter_upwards [late, eventually_gt_atTop (0 : ℕ)] with j hj hj'
    exact (density_integrable rh hj).sub (modes_integrable S hj')
  intro x hx
  obtain ⟨g, hg, he⟩ := hS x hx
  obtain ⟨δ, hδ, ht⟩ := simple_pole_integral hg he
  refine ⟨δ, hδ, ?_⟩
  have hh := (ht δ hδ le_rfl).const_mul (Real.exp 1 / (2 * Real.pi))
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  rw [← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [norm_difference rh S hj]
  have hu : 1 / 2 + approach j (x + t) = 1 / 2 + (x : ℂ) * Complex.I + approach j t := by
    unfold approach
    push_cast
    ring
  rw [hu]
  rfl

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.residual_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_exact

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.compact_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compact_error

end RiemannResearch.Analysis.QuadraticSelbergWindow
