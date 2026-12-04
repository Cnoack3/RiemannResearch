import RiemannResearch.Analysis.ConsecutiveOrdinateAiryGaps
import RiemannResearch.Analysis.StationaryCellDefects
import RiemannResearch.Analysis.UniformLabelLimits

/-!
# Index-stationary marked Palm sequences

This module isolates the exact measure-theoretic implication needed to add
horizontal and multiplicity marks to the consecutive-gap Palm limit.

The gap coordinate is the integer-indexed sequence used in
`ConsecutiveOrdinateAiryGaps`. A marked limit must retain, at each index,
both the gap and a nonnegative defect (for example, an off-critical-line
indicator or a nonsimplicity indicator).

`IndexStationaryMarkMeans` records the one-coordinate consequence of
stationarity under the integer index shift. If the limiting mean defect is
zero, stationarity makes every coordinate mean zero; nonnegativity then
forces all marks to vanish simultaneously almost surely.

This is a theorem about the limiting marked process. It does not by itself
transfer the conclusion back to every member of the original zeta sequence.
That requires a marked convergence theorem and a no-loss argument ruling out
sparse exceptional occurrences. Ordinary finite-dimensional convergence of
the unmarked gaps is not such an argument.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.StationaryMarkedPalmSequence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The coordinate marks have the same expectation at every integer index.
This is the marginal consequence of strict stationarity under index shifts. -/
def IndexStationaryMarkMeans (μ : Measure Ω) (f : ℤ → Ω → ℝ) : Prop :=
  ∀ j : ℤ, (∫ ω, f j ω ∂μ) = ∫ ω, f 0 ω ∂μ

/-- A nonnegative mark with zero stationary marginal mean vanishes at every
integer index on one common full-measure event. -/
theorem ae_all_zero_of_index_stationary_zero_mean
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℤ → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ)
    (hnonneg : ∀ j, 0 ≤ᵐ[μ] f j)
    (hstationary : IndexStationaryMarkMeans μ f)
    (hzero : (∫ ω, f 0 ω ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ j : ℤ, f j ω = 0 := by
  apply ae_all_iff.mpr
  intro j
  have hmean : (∫ ω, f j ω ∂μ) = 0 := (hstationary j).trans hzero
  exact (integral_eq_zero_iff_of_nonneg_ae (hnonneg j) (hf j)).mp hmean

/-- The stronger Cesàro formulation already used for stationary cell defects
also applies to index-marked Palm sequences. -/
theorem ae_all_zero_of_stationary_cesaro_zero
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℤ → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ)
    (hbounds : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ f j ω ∧ f j ω ≤ 1)
    (hstationary : IndexStationaryMarkMeans μ f)
    (hcesaro : ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ => (∑ j ∈ Finset.range n, f (j : ℤ) ω) / (n : ℝ))
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ j : ℤ, f j ω = 0 := by
  exact RiemannResearch.Analysis.StationaryCellDefects.ae_all_eq_zero_of_equal_means_and_cesaro_zero
      μ f hf hbounds hstationary hcesaro

/-- The empirical mean of a real-valued observable under uniform sampling of
the first `M` integer labels is exactly its integral under `UniformLabels`. -/
theorem uniform_label_mark_expectation
    (M : ℕ) (hM : 0 < M) (marks : ℕ → ℝ) :
    (∫ x, x ∂RiemannResearch.Analysis.UniformLabels.law M marks) =
      (∑ j ∈ Finset.range M, marks j) / (M : ℝ) := by
  exact RiemannResearch.Analysis.UniformLabels.integral_law
    M hM marks (fun x : ℝ => x) measurable_id

/-- A vanishing empirical exceptional fraction, once transferred to the
limiting Palm marginal, supplies the zero-mean input for index stationarity. -/
theorem marked_limit_no_exception
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℤ → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ)
    (hnonneg : ∀ j, 0 ≤ᵐ[μ] f j)
    (hstationary : IndexStationaryMarkMeans μ f)
    (htransferred_mean : (∫ ω, f 0 ω ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ j : ℤ, f j ω = 0 :=
  ae_all_zero_of_index_stationary_zero_mean μ f hf hnonneg
    hstationary htransferred_mean

end RiemannResearch.Analysis.StationaryMarkedPalmSequence
