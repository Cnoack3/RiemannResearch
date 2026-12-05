import RiemannResearch.Analysis.StationaryMarkedPalmSequence
import RiemannResearch.RH.RiemannHypothesisStrip

/-!
# Support of the limiting horizontal mark and the actual zeta zeros

For the rooted marked ensemble, the absolute horizontal displacement is the
real coordinate at the sampled zero. A limiting law can give this coordinate
mean zero even when an individual label has a positive displacement. Here the
additional arithmetic hypothesis requires every open neighborhood of each
actual displacement to have positive mass under the limiting root law.
The consecutive-label sampling convention is discussed in Arias de Reyna
and Rodgers, https://arxiv.org/abs/2311.13441, §5.2.
-/

open MeasureTheory

namespace RiemannResearch.Analysis.StationaryMarkedPalmSequence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every actual absolute horizontal mark lies in the support of the
distinguished coordinate law, expressed by positive mass of open neighborhoods. -/
def CoversActualHorizontalMarks (μ : Measure Ω) (mark : Ω → ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
    ∀ U : Set ℝ, IsOpen U → |ρ.re - 1 / 2| ∈ U → 0 < μ (mark ⁻¹' U)

/-- Once the root mark vanishes almost surely, support coverage of all actual
horizontal marks is precisely the pointwise Riemann hypothesis. -/
theorem coversActualHorizontalMarks_iff_RH_of_ae_zero
    (μ : Measure Ω) [IsProbabilityMeasure μ] (mark : Ω → ℝ)
    (hzero : ∀ᵐ ω ∂μ, mark ω = 0) :
    CoversActualHorizontalMarks μ mark ↔ RiemannHypothesis := by
  rw [RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line]
  constructor
  · intro hcover ρ hz h₀ h₁
    by_contra hne
    have hpos : 0 < |ρ.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hmass := hcover ρ hz h₀ h₁ (Set.Ioi 0) isOpen_Ioi hpos
    have hempty : (mark ⁻¹' Set.Ioi (0 : ℝ)) =ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [hzero] with ω hω
      change (0 < mark ω) = False
      simp [hω]
    rw [measure_congr hempty, measure_empty] at hmass
    exact (lt_irrefl _ hmass)
  · intro hline ρ hz h₀ h₁ U _ hU
    have hmem : (0 : ℝ) ∈ U := by
      simpa [hline ρ hz h₀ h₁] using hU
    have hfull : (mark ⁻¹' U) =ᵐ[μ] (Set.univ : Set Ω) := by
      filter_upwards [hzero] with ω hω
      change (mark ω ∈ U) = True
      simp [hω, hmem]
    rw [measure_congr hfull, measure_univ]
    exact zero_lt_one

/-- The stationary zero-mean theorem supplies the almost sure premise at the root. -/
theorem coversActualHorizontalMarks_iff_RH_of_stationary_zero_mean
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℤ → Ω → ℝ)
    (hf : ∀ j, Integrable (f j) μ) (hnonneg : ∀ j, 0 ≤ᵐ[μ] f j)
    (hstationary : IndexStationaryMarkMeans μ f) (hmean : (∫ ω, f 0 ω ∂μ) = 0) :
    CoversActualHorizontalMarks μ (f 0) ↔ RiemannHypothesis := by
  apply coversActualHorizontalMarks_iff_RH_of_ae_zero
  exact (marked_limit_no_exception μ f hf hnonneg hstationary hmean).mono
    (fun _ h => h 0)

#print axioms coversActualHorizontalMarks_iff_RH_of_ae_zero
#print axioms coversActualHorizontalMarks_iff_RH_of_stationary_zero_mean

end RiemannResearch.Analysis.StationaryMarkedPalmSequence
