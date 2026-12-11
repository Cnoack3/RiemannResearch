import RiemannResearch.RH.ParetoLCMGrowingWitness
import RiemannResearch.RH.IntegerDPPMellinObstruction

/-! # The physical first-site residual is detected on growing unfolded bands

Only the legal physical projection is used. Its complement applied to the
first site is different from the reduced-Palm-minus-legal projection.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.RH.Pareto.SparseComposite
open QFullDivisorProjection CoefficientStabilization

/-- The actual full-divisor legal projections converge strongly to the
physical legal closure along this exact tower. -/
theorem lcmPhysicalLegalProjection_tendsto (f : ThresholdHilbert) :
    Tendsto (fun j => (paretoStage (compositePeriod j)).starProjection f)
      atTop (𝓝 (closedSpace.starProjection f)) := by
  have hm : Monotone (fun j => paretoStage (compositePeriod j)) :=
    fun _ _ hij => paretoStage_mono (compositePeriod_nested hij)
  have hco : ∀ m : ℕ, 1 < m → ∃ j, m ∣ (compositePeriod j : ℕ) :=
    fun m hm => (compositePeriod_exhausts m (by omega)).exists
  have hclosure : QFullDisplacement.paretoClosure = closedSpace := by
    unfold QFullDisplacement.paretoClosure QFullResidueProjection.legalSpan closedSpace
    rw [QParetoEquivalence.map_span_range]
    simp only [ZetaTwoParetoTransfer.toPareto_residueAtom,
      RiemannResearch.Analysis.ExhaustiveWalk.dictionaryClosure]
  have h := Submodule.starProjection_tendsto_closure_iSup
    (fun j => paretoStage (compositePeriod j)) hm f
  have ht : Tendsto (fun j => (paretoStage (compositePeriod j)).starProjection f)
      atTop (𝓝 (QFullDisplacement.paretoClosure.starProjection f)) := by
    simpa only [iSup_paretoStage_eq_full compositePeriod hco,
      QFullDisplacement.paretoClosure] using h
  have hproj (A B : Submodule ℝ ThresholdHilbert) [A.HasOrthogonalProjection]
      [B.HasOrthogonalProjection] (hab : A = B) : A.starProjection f = B.starProjection f := by
    subst B <;> rfl
  rwa [hproj _ _ hclosure] at ht

/-- Actual physical first-site residual at one running-LCM full-divisor stage. -/
def lcmFirstSiteResidual (j : ℕ) : ThresholdHilbert :=
  paretoPointHilbert 0 - (paretoStage (compositePeriod j)).starProjection (paretoPointHilbert 0)

/-- An off-line zero forces a uniform positive amount of the finite first-site
residual's Fourier energy on the pullback of one bounded physical band.
These unfolded windows grow with the log period. -/
theorem offLine_lcmFirstSiteResidual_band_floor (ρ : ℂ) (hρ : (1 / 2 : ℝ) < ρ.re)
    (hne : ρ ≠ 1) (hz : riemannZeta ρ = 0) (c : ℕ → ℝ) :
    let L (j : ℕ) := Real.log ((compositeIndex j : ℝ)+1)
    ∃ n : ℕ, ∀ᶠ j in atTop,
      IntegerDPP.mellinVacancyFloor ρ / 4 <
        ∫ x in physicalBandPullback (L j) (c j) (Icc (-(n : ℝ)) n),
          (L j)⁻¹ * ‖paretoMellinLogFourier (lcmFirstSiteResidual j)
            (c j/(2*Real.pi)+(L j)⁻¹*x)‖ ^ 2 := by
  let e := paretoPointHilbert 0
  have hr : Tendsto lcmFirstSiteResidual atTop (𝓝 (e - closedSpace.starProjection e)) :=
    tendsto_const_nhds.sub (lcmPhysicalLegalProjection_tendsto e)
  apply exists_band_eventually_recovers hr c
  have hb := IntegerDPP.mellinVacancyFloor_le_limitingVacancy ρ hρ hne hz
  change IntegerDPP.mellinVacancyFloor ρ ≤ 2 * ‖e - closedSpace.starProjection e‖ ^ 2 at hb
  have hp := IntegerDPP.mellinVacancyFloor_pos ρ hρ
  linarith

end RiemannResearch.RH.Pareto.SparseComposite
