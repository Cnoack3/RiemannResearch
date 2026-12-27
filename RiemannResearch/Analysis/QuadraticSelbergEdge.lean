/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPairIntegral
import RiemannResearch.Analysis.QuadraticSelbergCauchy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# Right-hand continuation at the endpoint of the spectrum

A germ of the Cauchy term at iB, continued from the right, agrees
with the exterior formula above the support. Only a single neighborhood
is required, with no continuation assumption at other ordinates.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- Analytic continuation to iB from the open right half-plane. -/
def RightGerm (f : ℂ → ℂ) (B : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F (B * Complex.I) ∧
    ∀ᶠ z in 𝓝 ((B : ℂ) * Complex.I), 0 < z.re → F z = f z

variable {B : ℝ}

theorem pole_above (μ : Measure (Set.Icc (-B) B)) [IsProbabilityMeasure μ]
    (z : ℂ) (hz : B < z.im) : AnalyticAt ℂ (poleTransform μ) z := by
  apply pair_analytic
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
  intro x
  have hdiv (u : ℂ) (hu : 0 < u.im) : AnalyticAt ℂ (fun s => 1 / s) u :=
    analyticAt_const.div analyticAt_id (show u ≠ 0 by rintro rfl; simp at hu)
  constructor
  · apply hdiv
    rw [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
    exact sub_pos.mpr (lt_of_le_of_lt x.property.2 hw)
  · apply hdiv
    rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    change B < w.im at hw
    linarith only [hw, x.property.1]

theorem rightGerm_above (μ : Measure (Set.Icc (-B) B)) [IsProbabilityMeasure μ]
    (h : RightGerm (poleTransform μ) B) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (B * Complex.I) ∧
      ∀ᶠ z in 𝓝 ((B : ℂ) * Complex.I), B < z.im → F z = poleTransform μ z := by
  obtain ⟨F, hF, he⟩ := h
  refine ⟨F, hF, ?_⟩
  let c := (B : ℂ) * Complex.I
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hF.eventually_analyticAt.and he)
  let U := ball c r ∩ {z : ℂ | B < z.im}
  have hU : IsPreconnected U :=
    ((convex_ball c r).inter (convex_halfSpace_gt Complex.imLm.isLinear B)).isPreconnected
  let w := c + ((r/4 : ℝ) : ℂ) + ((r/4 : ℝ) : ℂ) * Complex.I
  have hw : w ∈ U := by
    constructor
    · rw [mem_ball, dist_eq_norm, show w - c = ((r/4 : ℝ) : ℂ) +
        ((r/4 : ℝ) : ℂ) * Complex.I by unfold w; ring]
      apply (norm_add_le _ _).trans_lt
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (show 0 < r / 4 by positivity)]
      linarith
    · change B < w.im
      simp [w,c]
      linarith
  have hw' : 0 < w.re := by
    simp [w,c]
    linarith
  have eq : EqOn F (poleTransform μ) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => (hball hz.1).1) (fun z hz => pole_above μ z hz.2) hU hw ?_
    filter_upwards [isOpen_ball.mem_nhds hw.1,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw'] with z hz hp
    exact (hball hz).2 hp
  filter_upwards [ball_mem_nhds c hr] with z hz
  exact fun hzi => eq ⟨hz,hzi⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.RightGerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RightGerm

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pole_above' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pole_above

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.rightGerm_above' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rightGerm_above

end RiemannResearch.Analysis.QuadraticSelbergWindow
