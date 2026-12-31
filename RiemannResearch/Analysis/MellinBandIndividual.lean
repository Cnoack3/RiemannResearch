import RiemannResearch.Analysis.MellinBandFormula
import RiemannResearch.Analysis.MellinBandTrace
import RiemannResearch.Analysis.MellinBandTransfer
import RiemannResearch.Analysis.MellinBandQuadratic
import RiemannResearch.Analysis.MellinBandMajorant
import RiemannResearch.Analysis.MellinBandCrowd
import RiemannResearch.Analysis.MellinBandSigned
import RiemannResearch.Analysis.MellinBandMoment
import RiemannResearch.Analysis.MellinSampleIndividual
import RiemannResearch.Analysis.MellinBandDefs
import RiemannResearch.Analysis.MellinSampleRodgers
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.MellinSampleDyadic
import RiemannResearch.Analysis.MellinBandTruncate
import RiemannResearch.Analysis.MellinSampleDecay
import RiemannResearch.Analysis.MellinSamplePositiveApplication
import RiemannResearch.Analysis.MellinBandCopies

/-!
# Individual Mellin sampling for the actual ordinates

Rodgers, *Tail bounds for counts of zeros and eigenvalues*, Theorem 1.1,
https://arxiv.org/abs/1502.05658. We use the Cauchy statistic and retain
the closed endpoints and inclusive threshold.

Hughes and Rudnick, *Linear statistics for zeros of Riemann's zeta function*,
https://arxiv.org/abs/math/0208220. The input needed here is a uniform
centered second-moment estimate at fixed large dilation. We prove the
estimate directly with the dyadic height measure and an explicit signed test.
We do not use a limiting variance formula.

The only number-theoretic hypothesis of the application is RH.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow

theorem trace_of_rh (rh : RiemannHypothesis) {h : ℝ → ℝ} (ha : admissibleHat h)
    {C : ℝ} (hC : 1 ≤ C) (hf : ∀ z, |spectrum h z| ≤ C/(1+z^2)) :
    TraceEstimate (spectrum h) :=
  trace_estimate rh (short_formula (band_formula rh)) ha hC hf (average_trace rh h ha.1)

/-- The crowd bound is uniform in both the threshold and height. -/
theorem uniform_crowd_of_rh (rh : RiemannHypothesis) : UniformCrowd := by
  apply uniform_of_majorant rh
  apply crowd_majorant rh
  apply trace_of_rh rh admissible_quad (by norm_num : (1:ℝ) ≤ 5)
  intro z
  obtain ⟨hl,hu⟩ := quad_profile_bounds z
  change |quadProfile z| ≤ _
  rwa [abs_of_nonneg ((by positivity : (0:ℝ) ≤ (1/4)/(1+z^2)).trans hl)]

theorem rodgers_of_rh (rh : RiemannHypothesis) : RodgersTail :=
  rodgersTail_of_uniform (uniform_crowd_of_rh rh)

theorem signed_trace_of_rh (rh : RiemannHypothesis) : TraceEstimate profile :=
  trace_of_rh rh admissible_signed (by norm_num : (1:ℝ) ≤ 514) profile_bound

/-- Quantitative dyadic second moment. The same constant works for all
dilations at least four once both explicit height conditions hold. -/
theorem signed_variance_of_rh (rh : RiemannHypothesis) :
    ∃ V : ℝ, ∀ d : ℝ, 4 ≤ d → ∀ T : ℝ, 1 < T → 52 ≤ Real.log T / d →
      d + 1 ≤ Real.log T / d →
      Integrable (fun t => (statisticAt profile (Real.log T / d) t - d/2)^2) (heightMeasure T) ∧
      (∫ t, (statisticAt profile (Real.log T / d) t - d/2)^2 ∂heightMeasure T) ≤ V :=
  signed_variance rh (signed_trace_of_rh rh)

/-- The multiplicity-weighted signed test gives the required centered moment. -/
theorem centered_moment_of_rh (rh : RiemannHypothesis) : CenteredMoment :=
  moment_of_trace rh (signed_trace_of_rh rh)

/-- A. The constants may depend on the finite set of centers. -/
theorem individual_of_rh (rh : RiemannHypothesis) (s : Finset Center) : Individual s :=
  individual_of_moment rh (rodgers_of_rh rh) (centered_moment_of_rh rh) s

/-- The resulting positive-part estimate at the logarithmic sampling scale. -/
theorem positive_window_of_rh (rh : RiemannHypothesis) (s : Finset Center) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop,
      actualPositive s R ≤ B * Real.exp (-c * MellinSampleDecay.rate (Real.log R)) :=
  positive_window_of_moment rh (rodgers_of_rh rh) (centered_moment_of_rh rh) s

end RiemannResearch.Analysis.UnitProbe.MellinSampling
