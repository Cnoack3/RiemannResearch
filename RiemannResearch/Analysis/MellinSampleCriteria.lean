import RiemannResearch.Analysis.MellinSampleAnalysis
import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleSmall
import RiemannResearch.Analysis.MellinSampleCrossing
import RiemannResearch.Analysis.MellinSampleEntire
import RiemannResearch.Analysis.MellinSampleUniqueness
import RiemannResearch.Analysis.MellinSamplePositiveApplication
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.MellinSampleNormalization
import Mathlib.Topology.Separation.Hausdorff

/-!
# Cosine tail convergence and one-sided sampling criteria

Source: *Mellin sampling at zeta ordinates*, pages 6–8. Under RH the
two-sided convergence criterion uses no line-crossing or level estimates.
The one-sided version is conditional on additional analytic input.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow ThreePrimeFirstGap
open RiemannResearch.Probability.OrderedPalm

theorem eq_of_tail (P Q : Law) (H : ℝ)
    (h : ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → H < ρ.im → gap P Q ρ.im = 0) :
    P = Q := by
  by_contra hn
  obtain ⟨u,hu⟩ := gap_nonzero hn
  exact hu (gap_zero_of_tail P Q H h u)

def CosineTail (H : ℝ) : Prop :=
  ∀ (s : Finset Center) (ρ : ℂ), IsNontrivialZero ρ → 0 < ρ.im → H < ρ.im →
    Tendsto (fun T => discrepancy s T ρ.im) atTop (𝓝 0)

/-- Exact convergence of just the real cosine samples on any ordinate tail
suffices, for the same shift and probes as in the one-sided criterion. -/
theorem unit_iff_cosine_tail (rh : RiemannHypothesis) (H : ℝ) :
    UnitLimit ordinarySine ↔ CosineTail H := by
  refine ⟨fun h s ρ _ _ _ => discrepancy_tendsto rh h s ρ.im, fun h => ?_⟩
  apply unit_of_laws rh
  intro s
  apply tendsto_nhds_of_unique_mapClusterPt
  intro P hP
  apply eq_of_tail P (target s) H
  intro ρ hρ hp hh
  have hl : MapClusterPt (gap P (target s) ρ.im) atTop (fun T => discrepancy s T ρ.im) :=
    hP.continuousAt_comp (continuous_gap (target s) ρ.im).continuousAt
  apply eq_of_nhds_neBot
  exact Filter.NeBot.mono hl (inf_le_inf_left _ (h s ρ hρ hp hh))

/-- The two quantitative inputs for sublevel sets. -/
structure Levels (F : ℝ → ℝ) : Prop where
  log_integral : ∃ M v : ℝ, 0 < M ∧ 0 < v ∧ Integrable (MellinSampleSmall.logWeight F M v)
  levels : ∀ b : ℝ, 0 < b → MellinSampleSmall.EndpointBudget (fun R =>
    fraction (fun u => |F u| ≤ Real.exp (-b * R)) R -
      volume.real (MellinSampleSmall.sublevel F b R) / R)

theorem levels_of_ne {P Q : Law} (hn : P ≠ Q) (h : Levels (gap P Q)) :
    LevelData (gap P Q) :=
  ⟨(continuous_real_gap P Q).measurable, gap_ae (gap_nonzero hn), h.log_integral, h.levels⟩

structure ArithmeticSignData (F : ℝ → ℝ) : Prop extends Levels F where
  lines : MellinSampleCrossing.Inputs F carrier bandHalf
  positive : MellinSampleSmall.EndpointBudget
    (fun R => fraction (fun u => 0 < F u) R - lengthRatio F R)

theorem sign_data {P Q : Law} (hn : P ≠ Q) (h : ArithmeticSignData (gap P Q)) :
    SignInputs (gap P Q) where
  crossings := MellinSampleCrossing.crossings lengthRatio (fun _ => rfl) h.lines
  transfer := MellinSampleSmall.transfer_of_endpoints h.positive
  small := thin_of_levels (levels_of_ne hn h.toLevels)

theorem one_sided_criteria (rh : RiemannHypothesis)
    (h : ∀ s : Finset Center, ∀ P : Law, P ≠ target s → ArithmeticSignData (gap P (target s))) :
    (UnitLimit ordinarySine ↔ criterion) ∧ (UnitLimit ordinarySine ↔ criterion503) := by
  have ha : AllSigns := fun s P hn => sign_data hn (h s P hn)
  exact ⟨unit_iff_criterion rh ha, unit_iff_503 rh ha⟩

theorem positive_criterion (rh : RiemannHypothesis) (h : MellinSampleGaussian.GuinandWeilEnvelope)
    (hl : ∀ s : Finset Center, ∀ P : Law, P ≠ target s → Levels (gap P (target s))) :
    UnitLimit ordinarySine ↔ ∀ s : Finset Center, ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∃ᶠ R in atTop, actualPositive s R ≤ C * Real.exp (-d*R) :=
  cofinal_criterion rh h fun s P hn => levels_of_ne hn (hl s P hn)

/-- One choice of constants works simultaneously for all finite sets and
all heights. -/
theorem uniform_signed (h : MellinSampleGaussian.GuinandWeilEnvelope) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ (s : Finset Center) (T : ℝ),
      |MellinSampleGaussian.average ordinate R (discrepancy s T)| ≤
        K * Real.exp (-c * R) := by
  obtain ⟨K,c,hK,hc,hR⟩ :=
    MellinSampleGaussian.signed_average_decay (comparison_of_guinand_weil h)
  refine ⟨K,c,hK,hc,?_⟩
  filter_upwards [hR] with R h s T
  exact h (actualLaw s T : Measure unitInterval) (target s : Measure unitInterval)
    inferInstance inferInstance

theorem different_laws_fail {P Q : Law} (hn : P ≠ Q) (h : ArithmeticSignData (gap P Q))
    {c : ℝ} (hc : 0 < c) :
    limsup (fraction (fun u => gap P Q u ≤ Real.exp (-c*u))) atTop ≤ 0.5000001886 :=
  upper_density MellinSampleGaussian.shift_bounds.1 (sign_data hn h) _ hc (fun _ h => h)

end RiemannResearch.Analysis.UnitProbe.MellinSampling
