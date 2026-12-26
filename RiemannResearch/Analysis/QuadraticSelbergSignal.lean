/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPairSeries
import RiemannResearch.Analysis.QuadraticSelbergEmpirical
import RiemannResearch.Analysis.QuadraticSelbergFixedPrime
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergWindow
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lean.Util.CollectAxioms

/-!
# A common sine transform for the localized Selberg averages

One compact empirical probability law represents all limiting
logarithmic samples and their underlying second moment. The samples
converge along the full sequence, even though the construction of the
law uses a subsequence. This single law applies to every prime.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- On a compact symmetric interval every sine sample is bounded by
the radius, independently of the frequency. -/
theorem sineSignal_bounded {B : ℝ} (μ : Measure (Set.Icc (-B) B))
    [IsProbabilityMeasure μ] : ∀ t, |sineSignal μ t| ≤ B := by
  intro t
  let f (x : Set.Icc (-B) B) := ((x : ℝ) : ℂ) *
    Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I)
  have h : ∀ᵐ x ∂μ, ‖f x‖ ≤ B := by
    filter_upwards [] with x
    unfold f
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      Real.exp_zero, mul_one]
    exact abs_le.mpr x.property
  calc
    _ ≤ ‖∫ x, f x ∂μ‖ := Complex.abs_im_le_norm _
    _ ≤ ∫ _x, B ∂μ := (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _) h)
    _ = B := by simp

/-- Under RH, the same compact law supplies the full sequence of
arithmetic sine limits and the limiting mean square. -/
theorem exists_sineSignal (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ μ : ProbabilityMeasure (Set.Icc (-B) B),
      (∀ p : ℕ, Tendsto (sineResponse residual p) atTop
        (𝓝 (sineSignal (μ : Measure (Set.Icc (-B) B)) (Real.log p)))) ∧
      energy = ∫ x, (x : ℝ)^2 ∂(μ : Measure (Set.Icc (-B) B)) := by
  obtain ⟨B, hb⟩ := residual_bounded rh
  obtain ⟨μ, n, hn, hu, hv⟩ := empirical_subseq residual hb id
  refine ⟨B, (abs_nonneg _).trans (hb 0), μ, ?_,
    tendsto_nhds_unique ((energy_limit rh).comp hn.tendsto_atTop) hv⟩
  intro p
  obtain ⟨z, hz⟩ := response_converges rh p
  have he := tendsto_nhds_unique (hu p) (hz.comp hn.tendsto_atTop)
  rw [sineSignal, he]
  exact ((Complex.continuous_im.tendsto z).comp hz).congr'
    (Eventually.of_forall fun M => (sineResponse_eq residual p M).symm)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sineSignal_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineSignal_bounded

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.exists_sineSignal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sineSignal

end RiemannResearch.Analysis.QuadraticSelbergWindow
