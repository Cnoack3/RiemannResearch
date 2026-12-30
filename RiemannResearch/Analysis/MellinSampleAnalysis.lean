import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleSmall
import RiemannResearch.Analysis.MellinSampleEntire
import RiemannResearch.Analysis.MellinSamplePositiveApplication
import RiemannResearch.Analysis.MellinSampleNormalization
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSampleRigidity

/-!
# Analytic inputs to the one-sided criterion

Source: *Mellin sampling at zeta ordinates*, pages 6–8. The local
logarithmic integral and the bounds for errors at endpoints are separated
from the limiting density calculation.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow ThreePrimeFirstGap
open RiemannResearch.Probability.OrderedPalm
open MellinSamplePositive

/-- Conditions for the level sets in the real-variable part of page 7. -/
structure LevelData (F : ℝ → ℝ) : Prop where
  measurable : Measurable F
  nonvanishing : ∀ᵐ t, F t ≠ 0
  log_integral : ∃ M v : ℝ, 0 < M ∧ 0 < v ∧ Integrable (MellinSampleSmall.logWeight F M v)
  levels : ∀ b : ℝ, 0 < b → MellinSampleSmall.EndpointBudget (fun R =>
    fraction (fun u => |F u| ≤ Real.exp (-b * R)) R -
      volume.real (MellinSampleSmall.sublevel F b R) / R)

theorem thin_of_levels {F : ℝ → ℝ} (h : LevelData F) (c : ℝ) (hc : 0 < c) :
    Tendsto (fraction (fun u => |F u| ≤ Real.exp (-c * u))) atTop (𝓝 0) := by
  obtain ⟨M,v,hM,hv,hl⟩ := h.log_integral
  exact MellinSampleSmall.small_density h.measurable hM hv h.nonvanishing hl
    (fun b hb => MellinSampleSmall.transfer_of_endpoints (h.levels b hb)) c hc

theorem positive_inputs_of_levels (h : MellinSampleGaussian.GuinandWeilEnvelope)
    (hl : ∀ s : Finset Center, ∀ P : Law, P ≠ target s → LevelData (gap P (target s))) :
    PositiveInputs where
  comparison := comparison_of_guinand_weil h
  summable := weight_sum
  count_pos := count_atTop.eventually (eventually_gt_atTop 0)
  small := fun s P hn => thin_of_levels (hl s P hn)
  mass_ratio := mass_ratio
  count_ratio := fun ε _ he => count_ratio (by linarith)

theorem cofinal_criterion (rh : RiemannHypothesis)
    (h : MellinSampleGaussian.GuinandWeilEnvelope)
    (hl : ∀ s : Finset Center, ∀ P : Law, P ≠ target s → LevelData (gap P (target s))) :
    UnitLimit ordinarySine ↔ ∀ s : Finset Center, ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∃ᶠ R in atTop, actualPositive s R ≤ C * Real.exp (-d*R) :=
  unit_iff_cofinal_positive rh (positive_inputs_of_levels h hl)

end RiemannResearch.Analysis.UnitProbe.MellinSampling
