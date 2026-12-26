/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPairSeries
import RiemannResearch.Analysis.QuadraticSelbergSampling
import RiemannResearch.Analysis.QuadraticSelbergCauchy
import RiemannResearch.Analysis.QuadraticSelbergSeparation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Abel cancellation after summing in the prime variable

The unnormalized Dirichlet series has a finite one-sided limit, with
the mass away from zero contributing exactly once. Multiplication by
the displacement therefore gives zero. This calculation concerns the
weighted sum over all prime powers. No individual vanishing is used.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

variable {B : ℝ}
local notation "K" => Set.Icc (-B) B

open Classical in
theorem pole_abel_limit (μ : Measure K) [IsProbabilityMeasure μ] :
    Tendsto (fun u : ℝ => poleTransform μ u) (𝓝[>] 0)
      (𝓝 (((∫ x : K, if (x : ℝ) = 0 then (0 : ℝ) else 1 ∂μ) : ℝ) : ℂ)) := by
  let f (u : ℝ) (x : K) := (x : ℝ)^2 / (u^2 + (x : ℝ)^2)
  let g (x : K) := if (x : ℝ) = 0 then (0 : ℝ) else 1
  have hm : ∀ᶠ u in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (f u) μ := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hp : 0 < u := hu
    exact ((continuous_subtype_val.pow 2).div (continuous_const.add
      (continuous_subtype_val.pow 2)) (fun x => by positivity) :
        Continuous (f u)).aestronglyMeasurable
  have hb : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂μ, ‖f u x‖ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hp : 0 < u := hu
    filter_upwards [] with x
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun u => f u x) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
    filter_upwards [] with x
    by_cases hx : (x : ℝ) = 0
    · simp [f, g, hx]
    have hs : (x : ℝ)^2 ≠ 0 := pow_ne_zero _ hx
    have hc : ContinuousAt (fun u : ℝ => f u x) 0 :=
      continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const)
        (by simpa using hs)
    simpa [f, g, hx, div_self hs] using
      (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun _ : K => (1 : ℝ)) hm hb (integrable_const _) ht
  refine ((Complex.continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (pole_real μ u hu).symm

theorem abel_cancellation (rh : RiemannHypothesis)
    (μ : Measure K) [IsProbabilityMeasure μ] :
    Tendsto (fun u : ℝ => (u : ℂ) * sampleDirichlet (sineSignal μ) u)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,hA,he⟩ := sine_series_separation rh μ
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).continuousWithinAt
      (s := Set.Ioi 0) |>.tendsto
  have h := ht.mul ((((hA 0 (by norm_num)).continuousAt.tendsto).comp ht).add
    (pole_abel_limit μ))
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [he u hu]
  rfl

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pole_abel_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pole_abel_limit

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.abel_cancellation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abel_cancellation

end RiemannResearch.Analysis.QuadraticSelbergWindow
