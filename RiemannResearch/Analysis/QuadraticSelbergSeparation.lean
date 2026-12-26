/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPairIntegral
import RiemannResearch.Analysis.QuadraticSelbergPairSeries
import RiemannResearch.Analysis.QuadraticSelbergSampling
import RiemannResearch.Analysis.QuadraticSelbergPrimeAnalytic
import RiemannResearch.Analysis.QuadraticSelbergCauchy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Separation of the arithmetic sine series from its Cauchy term

The sample variable is the logarithm of the base of the von Mangoldt
coefficient. All prime powers occur. The paired translates of the regular
part of the logarithmic derivative remain holomorphic across the axis.
This leaves precisely the paired pole transform.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

variable {B : ℝ}
local notation "K" => Set.Icc (-B) B

/-- The whole contribution away from the pole extends to Re z > -1/2.
The identity on Re z > 0 is exact, before any estimate on prime samples. -/
theorem sine_series_separation (rh : RiemannHypothesis) (μ : Measure K) [IsProbabilityMeasure μ] :
    ∃ A : ℂ → ℂ, (∀ z : ℂ, -(1 : ℝ) / 2 < z.re → AnalyticAt ℂ A z) ∧
      ∀ z : ℂ, 0 < z.re →
        sampleDirichlet (sineSignal μ) z = A z + poleTransform μ z := by
  obtain ⟨R, hr, hs⟩ := prime_analytic_part rh
  have hreg (z : ℂ) (hz : -(1 : ℝ) / 2 < z.re) (t : K) :
      AnalyticAt ℂ R (z - (t : ℝ) * Complex.I) ∧ AnalyticAt ℂ R (z + (t : ℝ) * Complex.I) := by
    constructor <;> apply hr <;> simpa using hz
  refine ⟨pairIntegral μ R, fun z hz => pair_analytic μ ?_, ?_⟩
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact hreg w hw
  intro z hz
  have hp (t : K) :
      AnalyticAt ℂ (fun w => 1 / w) (z - (t : ℝ) * Complex.I) ∧
      AnalyticAt ℂ (fun w => 1 / w) (z + (t : ℝ) * Complex.I) := by
    have hdiv (w : ℂ) (hw : 0 < w.re) : AnalyticAt ℂ (fun w => 1 / w) w :=
      analyticAt_const.div analyticAt_id (show w ≠ 0 by rintro rfl; simp at hw)
    constructor <;> apply hdiv <;> simpa using hz
  rw [pair_series μ (h := fun w => R w + 1 / w) hs z hz]
  unfold poleTransform pairIntegral
  rw [← integral_add (pair_integrable μ (hreg z (by linarith))) (pair_integrable μ hp)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [sinePair]
  ring

/-- A continuation of the sampled series to any wider half-plane forces
vanishing of the second moment. Only agreement on the right is required. -/
theorem sample_continuation_zero (rh : RiemannHypothesis) (hB : 0 ≤ B)
    (μ : Measure K) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) {D : ℂ → ℂ}
    (hd : ∀ z : ℂ, -a < z.re → AnalyticAt ℂ D z)
    (he : ∀ z : ℂ, 0 < z.re → D z = sampleDirichlet (sineSignal μ) z) :
    (∫ x : K, (x : ℝ)^2 ∂μ) = 0 := by
  obtain ⟨A,hA,h⟩ := sine_series_separation rh μ
  apply pole_continuation_zero_moment μ hB (F := fun z => D z - A z)
    (show 0 < min a (1/2) from lt_min ha (by norm_num))
  · intro z hz
    exact (hd z (by linarith [min_le_left a (1/2)])).sub
      (hA z (by linarith [min_le_right a (1/2)]))
  · intro z hz
    rw [he z hz, h z hz, add_sub_cancel_left]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sine_series_separation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sine_series_separation

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sample_continuation_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_continuation_zero

end RiemannResearch.Analysis.QuadraticSelbergWindow
