/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Paired imaginary translates of a holomorphic function

The real signal takes values in a compact interval. Pairing opposite
translates extracts the sine factor. Compactness gives a common local
majorant for differentiation of their integral.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- The two translates carry opposite signs and the original signal weight. -/
def sinePair (h : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  t * (h (z - t * Complex.I) - h (z + t * Complex.I)) / (2 * Complex.I)

variable {B : ℝ}
local notation "K" => Set.Icc (-B) B

def pairIntegral (μ : Measure K) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t, sinePair h z (t : ℝ) ∂μ

private theorem pair_continuous {h : ℂ → ℂ} {z : ℂ} {t : K}
    (hm : AnalyticAt ℂ h (z - (t : ℝ) * Complex.I))
    (hp : AnalyticAt ℂ h (z + (t : ℝ) * Complex.I)) :
    ContinuousAt (fun p : ℂ × K => sinePair h p.1 p.2) (z,t) := by
  have hx : Continuous (fun p : ℂ × K => ((p.2 : ℝ) : ℂ)) := by fun_prop
  have gm : ContinuousAt (fun p : ℂ × K => p.1 - ((p.2 : ℝ) : ℂ) * Complex.I) (z,t) :=
    (continuous_fst.sub (hx.mul continuous_const)).continuousAt
  have gp : ContinuousAt (fun p : ℂ × K => p.1 + ((p.2 : ℝ) : ℂ) * Complex.I) (z,t) :=
    (continuous_fst.add (hx.mul continuous_const)).continuousAt
  have h1 := ContinuousAt.comp (f := fun p : ℂ × K => p.1 - ((p.2 : ℝ) : ℂ) * Complex.I)
    hm.continuousAt gm
  have h2 := ContinuousAt.comp (f := fun p : ℂ × K => p.1 + ((p.2 : ℝ) : ℂ) * Complex.I)
    hp.continuousAt gp
  exact (hx.continuousAt.mul (h1.sub h2)).div_const _

theorem pair_integrable (μ : Measure K) [IsFiniteMeasure μ] {h : ℂ → ℂ} {z : ℂ}
    (ha : ∀ t : K, AnalyticAt ℂ h (z - (t : ℝ) * Complex.I) ∧
      AnalyticAt ℂ h (z + (t : ℝ) * Complex.I)) :
    Integrable (fun t : K => sinePair h z t) μ := by
  have hc : Continuous (fun t : K => sinePair h z t) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (pair_continuous (ha t).1 (ha t).2).comp
      (continuous_const.prodMk continuous_id).continuousAt
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

private theorem pair_derivative {h : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hm : AnalyticAt ℂ h (z - t * Complex.I)) (hp : AnalyticAt ℂ h (z + t * Complex.I)) :
    HasDerivAt (fun w => sinePair h w t) (sinePair (deriv h) z t) z := by
  have h₁ := hm.differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).sub_const ((t : ℂ) * Complex.I))
  have h₂ := hp.differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).add_const ((t : ℂ) * Complex.I))
  simpa only [sinePair, Function.comp_def, id_eq, mul_one, Pi.sub_apply] using
    (((h₁.sub h₂).const_mul (t : ℂ)).div_const (2 * Complex.I))

theorem pair_analytic (μ : Measure K) [IsFiniteMeasure μ] {h : ℂ → ℂ} {z : ℂ}
    (ha : ∀ᶠ w in 𝓝 z, ∀ t : K, AnalyticAt ℂ h (w - (t : ℝ) * Complex.I) ∧
      AnalyticAt ℂ h (w + (t : ℝ) * Complex.I)) :
    AnalyticAt ℂ (pairIntegral μ h) z := by
  let D (w : ℂ) := ∀ t : K, AnalyticAt ℂ h (w - (t : ℝ) * Complex.I) ∧
      AnalyticAt ℂ h (w + (t : ℝ) * Complex.I)
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show {w | D w} ∈ 𝓝 z from ha)
  let F (w : ℂ) (t : K) := sinePair h w t
  let F' (w : ℂ) (t : K) := sinePair (deriv h) w t
  have hd (w : ℂ) (hw : w ∈ closedBall z r) : D w := hsub hw
  have hc : ContinuousOn (fun p : ℂ × K => F' p.1 p.2)
      (closedBall z r ×ˢ univ) := by
    intro p hp
    exact (pair_continuous (hd p.1 hp.1 p.2).1.deriv
      (hd p.1 hp.1 p.2).2.deriv).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z r).prod isCompact_univ).exists_bound_of_continuousOn hc
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ball_mem_nhds z hr] with w hw
  have hn := isOpen_ball.mem_nhds hw
  have hdw := hd w (ball_subset_closedBall hw)
  have hd' := pair_integrable μ (h := deriv h) (z := w)
    (fun t => ⟨(hdw t).1.deriv,(hdw t).2.deriv⟩)
  have hm : ∀ᶠ u in 𝓝 w, AEStronglyMeasurable (F u) μ := by
    filter_upwards [hn] with u hu
    exact (pair_integrable μ (hd u (ball_subset_closedBall hu))).aestronglyMeasurable
  have hb : ∀ᵐ t ∂μ, ∀ u ∈ ball z r, ‖F' u t‖ ≤ C :=
    Eventually.of_forall fun t u hu => hC (u,t) ⟨ball_subset_closedBall hu, trivial⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => C) hn hm (pair_integrable μ hdw)
    hd'.aestronglyMeasurable hb (integrable_const C)
    (Eventually.of_forall fun t u hu => pair_derivative
      (hd u (ball_subset_closedBall hu) t).1
      (hd u (ball_subset_closedBall hu) t).2)).2.differentiableAt

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pair_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_integrable

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pair_analytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_analytic

end RiemannResearch.Analysis.QuadraticSelbergWindow
