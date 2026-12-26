/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dyadic Pareto window with quantitative smoothing error

The probability kernel only needs a finite first absolute moment.
The norm estimate is with respect to Lebesgue measure in the log coordinate.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.Analysis.ParetoDyadicSmoothing

def test : ℝ → ℝ := (Ioc 0 (Real.log 2)).indicator (fun x => Real.exp (x/2))

theorem test_measurable : Measurable test :=
  (measurable_id.div_const (2:ℝ)).exp.indicator measurableSet_Ioc

theorem test_integrable : Integrable test := by
  have h : Continuous (fun x : ℝ => Real.exp (x/2)) := by fun_prop
  exact ((h.integrableOn_Icc (a := 0) (b := Real.log 2)).mono_set
    Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc

theorem test_bounds (x : ℝ) : 0 ≤ test x ∧ test x ≤ 2 := by
  rw [test, indicator]
  split
  next h =>
    refine ⟨(Real.exp_pos _).le, ?_⟩
    refine (Real.exp_le_exp.mpr (show x/2 ≤ Real.log 2 by linarith [h.1,h.2])).trans ?_
    exact (Real.exp_log (by norm_num : (0:ℝ)<2)).le
  next => norm_num

theorem test_step {v : ℝ} (hv : 0 ≤ v) (x : ℝ) :
    |test (x-v) - test x| ≤ test x - test (x-v) +
      (Ioc (Real.log 2) (Real.log 2 + v)).indicator (fun _ => (4:ℝ)) x := by
  have hx := test_bounds x
  have hy := test_bounds (x-v)
  by_cases h : x ∈ Ioc (Real.log 2) (Real.log 2 + v)
  · rw [indicator_of_mem h, abs_le]
    constructor <;> linarith
  rw [indicator_of_notMem h]
  have hh : test (x-v) ≤ test x := by
    by_cases hi : x-v ∈ Ioc 0 (Real.log 2)
    · have hj : x ∈ Ioc 0 (Real.log 2) := by
        exact ⟨by linarith [hi.1], le_of_not_gt fun hg => h ⟨hg, by linarith [hi.2]⟩⟩
      rw [test, indicator_of_mem hi, indicator_of_mem hj]
      exact Real.exp_le_exp.mpr (by linarith)
    · rw [test, indicator_of_notMem hi]
      exact hx.1
  rw [abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith

theorem translate_pos {v : ℝ} (hv : 0 ≤ v) :
    (∫ x : ℝ, |test (x-v) - test x|) ≤ 4 * v := by
  have hi := test_integrable.comp_sub_right v
  have hj : Integrable ((Ioc (Real.log 2) (Real.log 2 + v)).indicator (fun _ => (4:ℝ))) := by
    exact (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  refine (integral_mono (hi.sub test_integrable).abs
    ((test_integrable.sub hi).add hj) (test_step hv)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (test_integrable.sub hi) hj]
  simp only [Pi.sub_apply]
  rw [integral_sub test_integrable hi,
    integral_sub_right_eq_self, sub_self, zero_add, integral_indicator_const _ measurableSet_Ioc,
    Measure.real, Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hv, smul_eq_mul]
  exact le_of_eq (mul_comm _ _)

theorem translate (v : ℝ) :
    (∫ x : ℝ, |test (x-v) - test x|) ≤ 4 * |v| := by
  rcases le_total 0 v with h|h
  · rw [abs_of_nonneg h]
    exact translate_pos h
  · rw [abs_of_nonpos h]
    have ht := translate_pos (neg_nonneg.mpr h)
    rw [← integral_sub_right_eq_self (fun x => |test (x- -v) - test x|) v] at ht
    simpa only [sub_neg_eq_add, sub_add_cancel, abs_sub_comm (test _) (test (_ - v))] using ht


variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

def smooth (M x : ℝ) := ∫ y : ℝ, test (x - y/M) ∂μ

theorem test_integrable_shift (M x : ℝ) :
    Integrable (fun y : ℝ => test (x - y/M)) μ := by
  refine (integrable_const (2:ℝ)).mono' ?_ ?_
  · exact (test_measurable.comp (measurable_const.sub
      (measurable_id.div_const M))).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (test_bounds _).1]
    exact (test_bounds _).2

theorem smooth_bounds (M x : ℝ) : 0 ≤ smooth μ M x ∧ smooth μ M x ≤ 2 := by
  constructor
  · exact integral_nonneg fun y => (test_bounds _).1
  · have hh := integral_mono (test_integrable_shift μ M x)
      (integrable_const (2:ℝ)) (fun y => (test_bounds (x-y/M)).2)
    simpa [smooth] using hh

theorem integrated_shift (M : ℝ) :
    Integrable (fun p : ℝ × ℝ => test (p.1-p.2/M)) (volume.prod μ) := by
  apply (integrable_prod_iff' (test_measurable.comp
    (measurable_fst.sub (measurable_snd.div_const M))).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with y using test_integrable.comp_sub_right (y/M)
  · change Integrable (fun y : ℝ => ∫ x : ℝ, ‖test (x-y/M)‖) μ
    have he (y : ℝ) : (∫ x : ℝ, ‖test (x-y/M)‖) = ∫ x : ℝ, ‖test x‖ :=
      integral_sub_right_eq_self (fun x => ‖test x‖) (y/M)
    simp_rw [he]
    exact integrable_const _

theorem smooth_l1 {M : ℝ} (hm : 0 < M) (hi : Integrable (fun y : ℝ => |y|) μ) :
    (∫ x : ℝ, |smooth μ M x - test x|) ≤ 4 * (∫ y : ℝ, |y| ∂μ) / M := by
  let F : ℝ → ℝ → ℝ := fun x y => |test (x-y/M) - test x|
  have hF : Integrable (Function.uncurry F) (volume.prod μ) :=
    ((integrated_shift μ M).sub (test_integrable.comp_fst μ)).abs
  have hS : Integrable (smooth μ M) := (integrated_shift μ M).integral_prod_left
  have hb (x : ℝ) : |smooth μ M x - test x| ≤ ∫ y, F x y ∂μ := by
    have ht := abs_integral_le_integral_abs (μ := μ) (f := fun y : ℝ => test (x-y/M) - test x)
    rw [integral_sub (test_integrable_shift μ M x) (integrable_const _),
      integral_const, probReal_univ, one_smul] at ht
    exact ht
  refine (integral_mono (hS.sub test_integrable).abs hF.integral_prod_left hb).trans ?_
  change (∫ x : ℝ, ∫ y : ℝ, F x y ∂μ) ≤ _
  rw [integral_integral_swap hF, ← integral_const_mul, ← integral_div]
  refine integral_mono hF.integral_prod_right ((hi.const_mul 4).div_const M) ?_
  intro y
  have ht := translate (y / M)
  rw [abs_div, abs_of_pos hm, ← mul_div_assoc] at ht
  exact ht

theorem square_budget {M : ℝ} (hm : 0 < M) (hi : Integrable (fun y : ℝ => |y|) μ) :
    Integrable (fun x => |(smooth μ M x)^2 - (test x)^2|) ∧
    (∫ x : ℝ, |(smooth μ M x)^2 - (test x)^2|) ≤ 16 * (∫ y : ℝ, |y| ∂μ) / M := by
  have hS : Integrable (smooth μ M) := (integrated_shift μ M).integral_prod_left
  have hb (x : ℝ) : |(smooth μ M x)^2 - (test x)^2| ≤
      4 * |smooth μ M x - test x| := by
    have hs := smooth_bounds μ M x
    have ht := test_bounds x
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hs.1 ht.1)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h1 := ((hS.sub test_integrable).abs).const_mul 4
  have h2 : Integrable (fun x => |(smooth μ M x)^2 - (test x)^2|) := by
    refine h1.mono' ?_ ?_
    · exact ((hS.aestronglyMeasurable.pow 2).sub
        (test_integrable.aestronglyMeasurable.pow 2)).norm
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_abs]
      exact hb x
  refine ⟨h2,(integral_mono h2 h1 hb).trans ?_⟩
  rw [integral_const_mul]
  have h3 := mul_le_mul_of_nonneg_left (smooth_l1 μ hm hi) (by norm_num : (0:ℝ) ≤ 4)
  exact h3.trans (le_of_eq (by ring))

/--
info: 'RiemannResearch.Analysis.ParetoDyadicSmoothing.translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms translate

/--
info: 'RiemannResearch.Analysis.ParetoDyadicSmoothing.square_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms square_budget

end RiemannResearch.Analysis.ParetoDyadicSmoothing
end
