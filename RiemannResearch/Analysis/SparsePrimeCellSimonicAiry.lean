/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparsePrimeCellWeakLimit
import RiemannResearch.Analysis.ActualSimonicSelbergQuarter
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Alternative Simonič density source with a common Brownian coupling -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate
variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K,ℝ)]
  [BorelSpace C(K,ℝ)] [SecondCountableTopology C(K,ℝ)]

/-- Pushforward law of a random compact field on a specified sample space. -/
def compactFieldLaw {E Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → E) (hf : AEMeasurable f ν) :
    ProbabilityMeasure E := ⟨ν.map f, Measure.isProbabilityMeasure_map hf⟩

/-- Paper-level inputs for the actual cumulative experiment. The near-line
density statement is Simonič's explicit dyadic version of Selberg. The strong
rows link the original Haar field to the Brownian field. The DOV input is
compact convergence in probability in its coupling, indexed by integer row
number. The height cutoff and the original orbit law are both handled here. -/
theorem modified_orbit_reflected_signed_of_couplings {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (hs : SimonicDyadicSource) (B : ℕ → Ξ → C(K,ℝ)) (A : Ξ → C(K,ℝ))
    (hB : ∀ n, AEMeasurable (B n) ν) (hA : AEMeasurable A ν)
    (s : CubicStrongRows μ K (cubicHaarField K .decreasing)
          (fun T => compactFieldLaw ν (B (rows T)) (hB (rows T))))
    (hDOV : TendstoInMeasure ν B atTop A) :
    Tendsto (fun T => sampleLaw T (fun ρ =>
      (modifiedObservation K .orbit .decreasing T ρ, modifiedObservation K .pareto .decreasing T ρ,
       modifiedObservation K .ingham .decreasing T ρ))) atTop
      (𝓝 ((compactFieldLaw ν A hA).map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  have hlimit : Tendsto (fun n => compactFieldLaw ν (B n) (hB n)) atTop (𝓝 (compactFieldLaw ν A hA)) :=
    (hDOV.tendstoInDistribution hB).tendsto
  exact modified_orbit_reflected_signed_of_strong_rows K μ .decreasing
    (scaledHorizontalTight_of_density (by norm_num) (uniformSelbergDensity_quarter_of_simonic hs))
    _ _ s (hlimit.comp (rowCount_tendsto (by norm_num : (0:ℝ) < 1/5)))

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
