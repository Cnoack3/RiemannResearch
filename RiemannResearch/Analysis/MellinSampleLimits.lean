import RiemannResearch.Analysis.MellinSampleDensity
import RiemannResearch.Analysis.MellinSampleConsequences
import RiemannResearch.Analysis.MellinSamplePositiveApplication
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.UnitProbeReconstruction
import RiemannResearch.Analysis.SinePoissonIntegrability
import RiemannResearch.Analysis.XiPoissonSinePalm
import RiemannResearch.Probability.SineProcessExistence

/-!
# From the one-sided or positive-part test to the joint and Palm limits

All three sampling alternatives use the actual labelled ordinates.
The disjunction below is a hypothesis.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open PoissonWindow AriasRodgersHeight RiemannResearch.Probability.OrderedPalm
open DyadicFirstGapContour SinePalmGapBlockSieve PrimeCountingWindow

theorem sampling_limits (rh : RiemannHypothesis)
    (h : criterion503 ∨ criterion ∨ (∀ s : Finset Center, ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∃ᶠ R in atTop, actualPositive s R ≤ C * Real.exp (-d*R))) :
    UnitLimit ordinarySine ∧ JointLaplace ordinarySine ∧
    actualRationalHoleLimit ∧ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) ∧
      ∀ s : ℝ, 0 ≤ s → Tendsto (fun T => (dyadicLaw T : Measure ℝ).real (Ioi s))
        atTop (𝓝 (palmTwoGapVoid 0 s)) := by
  have hu : UnitLimit ordinarySine := by
    rcases h with h|h|h
    · exact (one_sided_iff rh).2.mpr h
    · exact (one_sided_iff rh).1.mpr h
    · exact (positive_of_rh rh).mpr h
  exact ⟨hu, jointLaplace_of_unit rh
    (sine_finite ordinarySine_spec.1 ordinarySine_spec.2) hu, unit_sine_palm rh hu⟩

end RiemannResearch.Analysis.UnitProbe.MellinSampling
