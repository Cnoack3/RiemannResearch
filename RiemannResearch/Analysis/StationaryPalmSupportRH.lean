import RiemannResearch.Analysis.ActualOrdinateAngularLaw
import RiemannResearch.Analysis.ActualZeroCauchyDensity
import RiemannResearch.Analysis.ActualZeroFixedStripConcentration
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.StationaryMarkedPalmSequence
import Mathlib.MeasureTheory.Measure.Support

/-!
# The anchored support condition for the marked stationary Palm route

A closed zero set containing almost every realization contains the support.
Applied at every integer label, this gives a sufficient condition to pass
from GLSS density one to a pointwise assertion for the original labeled
zeta configuration. The original origin and all horizontal and multiplicity
marks must survive the identification with the support of the Palm law.

The pair correlation and analytic window inputs are those of Goldston, Lee,
Schettler and Suriajaya, Part I, https://arxiv.org/abs/2503.15449.
The support and mark-identification conditions are additional hypotheses.
-/

noncomputable section
open Filter MeasureTheory Asymptotics Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.StationaryMarkedPalmSequence

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]

/-- Zero stationary mean forces zero marks at every point of the support
when the coordinate zero sets are closed. -/
theorem marks_zero_on_support (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℤ → Ω → ℝ) (hf : ∀ j, Integrable (f j) μ) (hn : ∀ j, 0 ≤ᵐ[μ] f j)
    (hs : IndexStationaryMarkMeans μ f) (hzero : (∫ ω, f 0 ω ∂μ) = 0)
    (hc : ∀ j, IsClosed {ω | f j ω = 0}) {x : Ω} (hx : x ∈ μ.support) :
    ∀ j : ℤ, f j x = 0 := by
  have ha := ae_all_zero_of_index_stationary_zero_mean μ f hf hn hs hzero
  intro j
  apply Measure.support_subset_of_isClosed (hc j) _ hx
  exact ha.mono fun ω hω => hω j

open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap

/-- Squared horizontal marks have unconditional mean tending to zero. An anchored
support theorem for these continuous marks would therefore suffice for RH
without using pair correlation or any information about multiplicity defects. -/
theorem rh_of_supported_horizontal_marks
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℤ → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hn : ∀ j, 0 ≤ᵐ[μ] f j)
    (hs : IndexStationaryMarkMeans μ f) (hc : ∀ j, IsClosed {ω | f j ω = 0})
    (hmean : Tendsto relativeEnergy atTop (𝓝 (∫ ω, f 0 ω ∂μ)))
    (x : Ω) (hx : x ∈ μ.support) (label : ℂ → ℤ)
    (hread : ∀ T, ∀ ρ ∈ cutoff T, f (label ρ) x = (ρ.re - 1 / 2) ^ 2) :
    RiemannHypothesis := by
  have henergy := relativeEnergy_tendsto_zero_of_fixedStrip
    (fixedStripConcentration_of_sublinearHorizontalEnergy sublinearHorizontalEnergy)
  have hm := marks_zero_on_support μ f hf hn hs (tendsto_nhds_unique hmean henergy) hc hx
  have hRH : (∀ T : ℝ, ∀ ρ ∈ cutoff T, ρ.re = 1 / 2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  apply hRH.mp
  intro T ρ hρ
  have heq := (hread T ρ hρ).symm.trans (hm (label ρ))
  by_contra hne
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)).ne' heq

#print axioms rh_of_supported_horizontal_marks

/-- Conditional transfer from positive-gap PCC to pointwise RH and positive-height
simplicity. The empirical-mean identification concerns the actual GLSS exceptional
fraction. The anchor is the original configuration, with each zero read at its label. -/
theorem rh_and_simple_of_positiveGapPCC_supported_marks
    (hp : PositiveGapPCC) (hF : FujiiArgumentIncrementUpper)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℤ → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hn : ∀ j, 0 ≤ᵐ[μ] f j)
    (hs : IndexStationaryMarkMeans μ f) (hc : ∀ j, IsClosed {ω | f j ω = 0})
    (hmean : Tendsto (fun T : ℝ => 1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 (∫ ω, f 0 ω ∂μ)))
    (x : Ω) (hx : x ∈ μ.support) (label : ℂ → ℤ)
    (hread : ∀ T, ∀ ρ ∈ cutoff T, f (label ρ) x =
      if ρ.re = 1 / 2 ∧ zeroMult ρ = 1 then 0 else 1) :
    RiemannHypothesis ∧ ∀ T, ∀ ρ ∈ cutoff T, zeroMult ρ = 1 := by
  have hN : ∀ᶠ T : ℝ in atTop, (Ncount 0 T : ℝ) ≠ 0 :=
    eventually_count_pos.mono fun T h => by exact_mod_cast h.ne'
  have hcrit := (isEquivalent_iff_tendsto_one hN).mp
    (glss_counts_of_positiveGapPCC hp hF).simpleCritical
  have hlim : Tendsto (fun T : ℝ => 1 - (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcrit
  have hm := marks_zero_on_support μ f hf hn hs (tendsto_nhds_unique hmean hlim) hc hx
  have hall (T : ℝ) (ρ : ℂ) (hρ : ρ ∈ cutoff T) : ρ.re = 1 / 2 ∧ zeroMult ρ = 1 := by
    by_contra h
    have he := hread T ρ hρ
    rw [if_neg h, hm (label ρ)] at he
    exact zero_ne_one he
  have hRH : (∀ T : ℝ, ∀ ρ ∈ cutoff T, ρ.re = 1 / 2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  exact ⟨hRH.mp (fun T ρ hρ => (hall T ρ hρ).1), fun T ρ hρ => (hall T ρ hρ).2⟩

#print axioms rh_and_simple_of_positiveGapPCC_supported_marks

end RiemannResearch.Analysis.StationaryMarkedPalmSequence
