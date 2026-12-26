/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergMellin
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.GaussianPolynomialFourier
import RiemannResearch.Analysis.GaussianFourierInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Fourier inversion for the log window on the line of absolute convergence
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open GaussianPolynomialFourier

def rightLine (t : ℝ) : ℂ := 2 + (t : ℂ) * Complex.I

private def test (u : ℝ) : ℂ := (window 1 (Real.exp u) : ℂ) * Complex.exp (2 * (u : ℂ))

private theorem test_cont : Continuous test := by
  unfold test window
  fun_prop (disch := intro x; exact (Real.exp_pos x).ne')

private theorem test_support : Function.support test ⊆ Ioc (-Real.log 2) (Real.log 2) := by
  intro u hu
  have hn := Function.mem_support.mp hu
  have hp := Real.exp_pos u
  have hw : window 1 (Real.exp u) ≠ 0 := by
    intro h
    simp [test, h] at hn
  constructor
  · by_contra! h
    have hs := Real.exp_le_exp.mpr h
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at hs
    apply hw
    exact max_eq_left (min_le_of_left_le (sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by linarith))))
  · by_contra! h
    have hs := Real.exp_le_exp.mpr h.le
    rw [Real.exp_log (by norm_num)] at hs
    apply hw
    exact max_eq_left (min_le_of_right_le (sub_nonpos.mpr ((div_le_iff₀ hp).mpr (by linarith))))

private theorem test_integrable : Integrable test :=
  (integrableOn_iff_integrable_of_support_subset test_support).mp
    (test_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private theorem transform_test (t : ℝ) :
    transform test (-t) = (2 * Real.pi : ℂ)⁻¹ * dyadicMellin (rightLine t) := by
  unfold transform dyadicMellin
  congr 1
  rw [intervalIntegral.integral_of_le (show -Real.log 2 ≤ Real.log 2 by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-Real.log 2) (Real.log 2))
      (f := fun u : ℝ => Complex.exp (-Complex.I * ↑(-t) * u) * test u)
      (fun x hx => mul_eq_zero_of_right _ (not_ne_iff.mp (mt (@test_support x) hx)))]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold test rightLine
  rw [mul_left_comm, ← Complex.exp_add, Complex.ofReal_neg]
  congr 2
  ring

theorem invert_window (h : Integrable (fun t => dyadicMellin (rightLine t))) (x : ℝ) :
    (∫ t : ℝ, Complex.exp (rightLine t * (-x : ℝ)) * dyadicMellin (rightLine t)) =
      (2 * Real.pi : ℂ) * (window 1 (Real.exp x) : ℂ) := by
  have hf : Integrable (transform test) := by
    have hs : Integrable (fun t : ℝ => transform test (-t)) := by
      simp_rw [transform_test]
      exact h.const_mul _
    simpa using hs.comp_neg
  have he := inverse_integral_eq test_integrable hf (test_cont.continuousAt (x := x))
  rw [← integral_neg_eq_self] at he
  let c := (2 * Real.pi : ℂ) * Complex.exp (-(2 * (x : ℂ)))
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  have hh := congrArg (fun y => c * y) he
  rw [← integral_const_mul] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · apply integral_congr_ae
    filter_upwards [] with t
    rw [transform_test, Complex.ofReal_neg, Complex.ofReal_neg]
    unfold rightLine c
    rw [show (2 + (t : ℂ) * Complex.I) * -(x : ℂ) =
        -(2 * (x : ℂ)) + Complex.I * x * -(t : ℂ) by ring, Complex.exp_add]
    field_simp
  · unfold c test
    rw [Complex.exp_neg]
    field_simp

end RiemannResearch.Analysis.QuadraticSelbergWindow
