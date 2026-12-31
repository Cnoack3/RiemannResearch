import RiemannResearch.Analysis.MellinSampleEndpoints
import RiemannResearch.Analysis.MellinSampleEnvelope
import RiemannResearch.Analysis.MellinSampleAnalysis
import RiemannResearch.Analysis.MellinSamplePositiveApplication
import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleCriteria
import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.MellinSampleRigidity

/-!
# Signed and positive averages under RH

Source: *Mellin sampling at zeta ordinates*, pages 5 and 8.
The height limit superior is outside the positive Gaussian sum.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow ThreePrimeFirstGap
open RiemannResearch.Probability.OrderedPalm

/-- B. The constants are independent of the finite set and height. -/
theorem uniform_signed_of_rh (rh : RiemannHypothesis) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ (s : Finset Center) (T : ℝ),
      |MellinSampleGaussian.average ordinate R (discrepancy s T)| ≤
        K * Real.exp (-c * R) :=
  uniform_signed (MellinSampleGaussian.envelope_of_rh rh)

/-- Exponential decay even along a cofinal set suffices. -/
theorem positive_of_rh (rh : RiemannHypothesis) :
    UnitLimit ordinarySine ↔ ∀ s : Finset Center, ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∃ᶠ R in atTop, actualPositive s R ≤ C * Real.exp (-d*R) :=
  positive_criterion rh (MellinSampleGaussian.envelope_of_rh rh) (fun _ _ hn => levels_of_rh rh hn)

/-- D. Failure of convergence forces zero logarithmic rate. -/
theorem dichotomy_of_rh (rh : RiemannHypothesis)
    (s : Finset Center) :
    (Tendsto (actualLaw s) atTop (𝓝 (target s)) ∧ ∀ R : ℝ, 0 < R → actualPositive s R = 0) ∨
    (¬ Tendsto (actualLaw s) atTop (𝓝 (target s))) ∧
      (∀ᶠ R in atTop, 0 < actualPositive s R) ∧
      Tendsto (fun R => Real.log (actualPositive s R) / R) atTop (𝓝 0) :=
  actual_positive_dichotomy (positive_inputs_of_levels
    (MellinSampleGaussian.envelope_of_rh rh)
    (fun _ _ hn => levels_of_ne hn (levels_of_rh rh hn))) s

end RiemannResearch.Analysis.UnitProbe.MellinSampling
