/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergMain
import RiemannResearch.Analysis.VerticalResidueShift
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Decay on the strip for the dyadic Selberg weight

The real parts of both exponential arguments are bounded above by
twice log 2 throughout the strip. Each denominator factor has norm
at least the absolute ordinate.
-/

noncomputable section
open MeasureTheory
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private theorem norm_two_power_le {s : ℂ} (hs : s.re ≤ 2) :
    ‖Complex.exp (s * Real.log 2)‖ ≤ 4 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hs (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
  rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  norm_num at h
  exact h

/-- Uniform quadratic decay of the weight on the closed strip. -/
theorem dyadicWeight_strip_bound {s : ℂ} (hl : 1 / 2 ≤ s.re) (hu : s.re ≤ 2)
    (ht : 1 ≤ |s.im|) : ‖dyadicWeight s‖ ≤ 22 * (1 + s.im ^ 2)⁻¹ := by
  have h : |s.im| ≤ ‖1 - s‖ := by
    simpa using Complex.abs_im_le_norm (1 - s)
  have h₀ := Complex.abs_im_le_norm s
  have h₁ : 0 < |s.im| := zero_lt_one.trans_le ht
  have hd : s.im ^ 2 ≤ ‖s * (1 - s)‖ := by
    rw [norm_mul, ← sq_abs, sq]
    exact mul_le_mul h₀ h (abs_nonneg _) (norm_nonneg _)
  have hp : 0 < ‖s * (1 - s)‖ := by
    rw [norm_mul]
    exact mul_pos (h₁.trans_le h₀) (h₁.trans_le h)
  have hn : s ≠ 1 := by
    intro he
    rw [he, Complex.one_im, abs_zero] at h₁
    exact lt_irrefl _ h₁
  rw [dyadicWeight_eq (norm_pos_iff.mp (h₁.trans_le h₀)) hn, norm_div]
  have hk : ‖(3 : ℂ) - Complex.exp (s * Real.log 2) -
      Complex.exp ((1 - s) * Real.log 2)‖ ≤ 11 := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (le_refl _)).trans ?_)
    have hu' : (1 - s).re ≤ 2 := by rw [Complex.sub_re, Complex.one_re]; linarith
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    linarith only [h3, norm_two_power_le hu, norm_two_power_le hu']
  apply (div_le_div_of_nonneg_right hk hp.le).trans
  rw [← div_eq_mul_inv, div_le_div_iff₀ hp (by positivity)]
  have hs : 1 ≤ s.im ^ 2 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one ht 2
  linarith only [hs, hd]

/-- A common majorant for every vertical line from the critical line to two. -/
theorem vertical_bound (Y : ℝ) {σ t : ℝ} (hl : 1 / 2 ≤ σ) (hu : σ ≤ 2)
    (ht : 1 ≤ |t|) :
    ‖Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * Y) *
      dyadicWeight ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (Real.exp (2 * |Y|) * 22) * (1 + t ^ 2)⁻¹ := by
  let s := (σ : ℂ) + (t : ℂ) * Complex.I
  have hr : s.re = σ := by simp [s]
  have hi : s.im = t := by simp [s]
  have hb := dyadicWeight_strip_bound (s := s) (hr.symm ▸ hl) (hr.symm ▸ hu) (hi.symm ▸ ht)
  rw [hi] at hb
  rw [norm_mul, mul_assoc]
  apply mul_le_mul _ hb (norm_nonneg _) (Real.exp_pos _).le
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  change (s * Y).re ≤ _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hr]
  exact (mul_le_mul_of_nonneg_left (le_abs_self Y) (by linarith : 0 ≤ σ)).trans
    (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

theorem vertical_integrable_strip (Y : ℝ) {σ : ℝ} (hl : 1 / 2 ≤ σ) (hu : σ ≤ 2) :
    Integrable (fun t : ℝ => Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * Y) *
      dyadicWeight ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  have hc : Continuous dyadicWeight := continuous_iff_continuousAt.mpr
    fun z => (dyadicWeight_analytic z).continuousAt
  exact integrable_of_continuous_of_cauchy_tail (by fun_prop)
    (fun _ ht => vertical_bound Y hl hu ht)

theorem vertical_integrable (Y : ℝ) :
    Integrable (fun t : ℝ => Complex.exp ((2 + (t : ℂ) * Complex.I) * Y) *
      dyadicWeight (2 + (t : ℂ) * Complex.I)) := by
  simpa only [Complex.ofReal_ofNat] using
    vertical_integrable_strip Y (σ := 2) (by norm_num) le_rfl

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.vertical_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vertical_integrable

end RiemannResearch.Analysis.QuadraticSelbergWindow
