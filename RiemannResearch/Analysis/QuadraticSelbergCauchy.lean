/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPairIntegral
import RiemannResearch.Analysis.QuadraticSelbergReflection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# An obstruction from the pole of the logarithmic derivative

The pole contributes the paired Cauchy transform of the distribution of
the signal. An analytic continuation to any larger right half-plane makes
this even transform constant by reflection. On the positive real axis its
values at one and two can coincide only at zero second moment.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

variable {B : ℝ}
local notation "K" => Set.Icc (-B) B

theorem sinePair_pole (u t : ℝ) (hu : 0 < u) :
    sinePair (fun z => 1 / z) (u : ℂ) t = ((t ^ 2 / (u ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  have hm : (u : ℂ) - t * Complex.I ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    exact hu.ne' (by simpa using h')
  have hp : (u : ℂ) + t * Complex.I ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    exact hu.ne' (by simpa using h')
  have hd : (u : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show u ^ 2 + t ^ 2 ≠ 0 by positivity)
  unfold sinePair
  push_cast
  field_simp
  ring_nf
  simp

variable (μ : Measure (Set.Icc (-B) B)) [IsProbabilityMeasure μ]

/-- The contribution of the simple pole at one, after shifting the
Dirichlet series by one and symmetrizing the two vertical lines. -/
def poleTransform (z : ℂ) : ℂ := pairIntegral μ (fun w => 1 / w) z

omit [IsProbabilityMeasure μ] in
private theorem pole_even (z : ℂ) : poleTransform μ (-z) = poleTransform μ z := by
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp only [sinePair]
  rw [show -z - ((x : ℝ) : ℂ) * Complex.I = -(z + ((x : ℝ) : ℂ) * Complex.I) by ring,
      show -z + ((x : ℝ) : ℂ) * Complex.I = -(z - ((x : ℝ) : ℂ) * Complex.I) by ring,
      div_neg, div_neg]
  ring

private theorem far_shift {z : ℂ} (hz : 2 * B + 2 < ‖z‖) (x : K) :
    1 < ‖z - ((x : ℝ) : ℂ) * Complex.I‖ ∧ 1 < ‖z + ((x : ℝ) : ℂ) * Complex.I‖ := by
  let y := ((x : ℝ) : ℂ) * Complex.I
  have hx : ‖y‖ ≤ B := by
    dsimp only [y]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr x.property
  change 1 < ‖z - y‖ ∧ 1 < ‖z + y‖
  have hb := (norm_nonneg y).trans hx
  constructor
  · linarith [norm_sub_norm_le z y]
  · have h := norm_sub_norm_le z (-y)
    rw [norm_neg, sub_neg_eq_add] at h
    linarith

private theorem pole_analytic (z : ℂ) (hz : 2 * B + 2 < ‖z‖) :
    AnalyticAt ℂ (poleTransform μ) z := by
  apply pair_analytic
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
  intro x
  obtain ⟨hm,hp⟩ := far_shift hw x
  exact ⟨analyticAt_const.div analyticAt_id (norm_pos_iff.mp (zero_lt_one.trans hm)),
    analyticAt_const.div analyticAt_id (norm_pos_iff.mp (zero_lt_one.trans hp))⟩

private theorem pole_bound (hB : 0 ≤ B) (z : ℂ) (hz : 2 * B + 2 < ‖z‖) :
    ‖poleTransform μ z‖ ≤ 2 * B + 2 := by
  change ‖∫ t : K, sinePair (fun w => 1 / w) z (t : ℝ) ∂μ‖ ≤ _
  have he : (2 * B + 2) * μ.real univ = 2 * B + 2 := by simp
  refine (norm_integral_le_of_norm_le_const ?_).trans he.le
  filter_upwards [] with t
  obtain ⟨hm,hp⟩ := far_shift hz t
  have aux (w : ℂ) (hw : 1 < ‖w‖) : ‖1 / w‖ ≤ 1 := by
    rw [norm_div, norm_one, div_le_iff₀ (zero_lt_one.trans hw), one_mul]
    exact hw.le
  unfold sinePair
  rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul (abs_le.mpr t.property)
    ((norm_sub_le _ _).trans (add_le_add (aux _ hm) (aux _ hp))) (norm_nonneg _) hB).trans ?_
  linarith

private def fraction (u : ℝ) (x : K) := (x : ℝ)^2 / (u^2 + (x : ℝ)^2)

private theorem int_fraction (u : ℝ) (hu : 0 < u) : Integrable (fraction (B := B) u) μ := by
  have hc : Continuous (fraction (B := B) u) := by
    unfold fraction
    exact (continuous_subtype_val.pow 2).div
      (continuous_const.add (continuous_subtype_val.pow 2)) (fun x => by positivity)
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

omit [IsProbabilityMeasure μ] in
theorem pole_real (u : ℝ) (hu : 0 < u) :
    poleTransform μ u = ((∫ x : K, (x : ℝ)^2 / (u^2 + (x : ℝ)^2) ∂μ : ℝ) : ℂ) := by
  unfold poleTransform pairIntegral
  simp_rw [fun x => sinePair_pole u x hu]
  rw [integral_complex_ofReal]

theorem pole_equal_zero_moment (h : poleTransform μ 1 = poleTransform μ 2) :
    (∫ x : K, (x : ℝ)^2 ∂μ) = 0 := by
  have h₁ := pole_real μ 1 (by norm_num)
  have h₂ := pole_real μ 2 (by norm_num)
  rw [Complex.ofReal_one] at h₁
  rw [Complex.ofReal_ofNat] at h₂
  have he : (∫ x, fraction 1 x ∂μ) = ∫ x, fraction 2 x ∂μ :=
    Complex.ofReal_injective (h₁.symm.trans (h.trans h₂))
  have hi := (int_fraction μ 1 (by norm_num)).sub (int_fraction μ 2 (by norm_num))
  have hnn : ∀ x : K, 0 ≤ fraction 1 x - fraction 2 x := by
    intro x
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
  have hz : (fun x : K => fraction 1 x - fraction 2 x) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg hnn hi).mp
    rw [integral_sub (int_fraction μ 1 (by norm_num)) (int_fraction μ 2 (by norm_num)), he,
      sub_self]
  have hzero : (fun x : K => (x : ℝ)^2) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [hz] with x hx
    change fraction 1 x - fraction 2 x = 0 at hx
    change (x : ℝ)^2 = 0
    by_contra hn
    have hpos := lt_of_le_of_ne (sq_nonneg (x : ℝ)) (Ne.symm hn)
    exact (ne_of_gt (sub_pos.mpr
      (show fraction 2 x < fraction 1 x from div_lt_div_of_pos_left hpos
        (by positivity) (by linarith)))) hx
  rw [integral_congr_ae hzero, integral_zero]

theorem pole_continuation_zero_moment (hB : 0 ≤ B)
    {F : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ z : ℂ, -a < z.re → AnalyticAt ℂ F z)
    (he : ∀ z : ℂ, 0 < z.re → F z = poleTransform μ z) :
    (∫ x : K, (x : ℝ)^2 ∂μ) = 0 := by
  apply pole_equal_zero_moment
  rw [← he 1 (by norm_num), ← he 2 (by norm_num)]
  exact even_extension_constant ha
    hf (pole_analytic μ) (pole_even μ) he (pole_bound μ hB) 1 2 (by norm_num) (by norm_num)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sinePair_pole' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinePair_pole

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pole_real' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pole_real

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pole_equal_zero_moment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pole_equal_zero_moment

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pole_continuation_zero_moment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pole_continuation_zero_moment

end RiemannResearch.Analysis.QuadraticSelbergWindow
