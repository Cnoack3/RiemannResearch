/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparsePrimeCellDyadic
import RiemannResearch.Analysis.ActualPrimeFieldAiryTransfer

/-! # The weak law of the four-cell prime modification

Coordinates in the main theorem are orbit, reflected, signed. They share
one sampled zero, and the limiting three coordinates share one sheet.

Ford–Zaharescu Lemma 2 gives the microscopic density input. KMT (1976),
Theorem 1, supplies the strong approximation for the original Haar rows.
Dauvergne–Ortmann–Virág, *The directed landscape*, Theorem 1.3, gives a
coupling of Brownian last passage with the parabolic Airy sheet on compacts.
The present module transfers an orbit field law. The paper-source module
then supplies its finite Haar, Brownian and Airy comparisons.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate

/-- The orbit component ignores the real part of the sampled zero. Thus its
four-cell discrepancy has a deterministic vanishing bound on every sample. -/
theorem eventually_modifiedOrbit_column_bound (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) : ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ,
      dist (modifiedObservation K .orbit order T ρ) (observation K .orbit order T ρ) ≤
        4 * (rows T : ℝ) ^ (-(4/3) : ℝ) := by
  filter_upwards [eventually_modifiedObservation_column_bound K order] with T h ρ
  have hz := h (⟨1/2,ρ.im⟩ : ℂ) .orbit
  change dist (modifiedObservation K .orbit order T ρ) (observation K .orbit order T ρ) ≤
    4 * (rows T : ℝ)^(-(4/3):ℝ) *
      Real.exp ((4*spikeScale T + spikeRoundoff T) * |(1/2:ℝ)-1/2|) at hz
  simpa only [sub_self,abs_zero,mul_zero,Real.exp_zero,mul_one] using hz

/-- Switch the first two components of a triple while retaining the third. -/
def orbitFirst {E : Type*} (x : E × E × E) : E × E × E := (x.2.1,x.1,x.2.2)

theorem continuous_orbitFirst {E : Type*} [TopologicalSpace E] :
    Continuous (orbitFirst (E:=E)) :=
  (continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk (continuous_snd.comp continuous_snd))

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- A weak limit of the original orbit field identifies the joint law after
the mean-square marked comparison and the four-cell perturbation. -/
theorem modified_orbit_reflected_signed_of_orbit (order : RowOrder) (ht : ScaledHorizontalTight)
    (sheet : ProbabilityMeasure C(K,ℝ))
    (ho : Tendsto (fun T => sampleLaw T (observation K .orbit order T)) atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (fun ρ =>
      (modifiedObservation K .orbit order T ρ, modifiedObservation K .pareto order T ρ,
       modifiedObservation K .ingham order T ρ))) atTop
      (𝓝 (sheet.map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  have hd : Continuous (diagonal (E:=C(K,ℝ))) :=
    continuous_id.prodMk (continuous_id.prodMk continuous_id)
  have hj := modified_three_tendsto_of_tight K order ht _
    (three_tendsto_diagonal K order sheet (by simpa only [orbit_sampleLaw] using ho))
  have hc := continuous_orbitFirst (E:=C(K,ℝ))
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hj hc
  simp_rw [sampleLaw_map _ _ _ hc.measurable] at h
  have he : (sheet.map hd.measurable.aemeasurable).map hc.measurable.aemeasurable =
      sheet.map hd.measurable.aemeasurable := by
    apply Subtype.ext
    change Measure.map orbitFirst (Measure.map diagonal (sheet : Measure C(K,ℝ))) =
      Measure.map diagonal (sheet : Measure C(K,ℝ))
    rw [Measure.map_map hc.measurable hd.measurable]
    rfl
  rw [he] at h
  exact h

/-- Law of the modified orbit, reflected and signed fields in the order used
in the passage experiment. Only the reference row coupling and the Brownian
limit have to be supplied on the probabilistic side. -/
theorem modified_orbit_reflected_signed_of_strong_rows {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (order : RowOrder) (ht : ScaledHorizontalTight)
    (brownian : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (fun ρ =>
      (modifiedObservation K .orbit order T ρ, modifiedObservation K .pareto order T ρ,
       modifiedObservation K .ingham order T ρ))) atTop
      (𝓝 (sheet.map (f:=diagonal)
        (continuous_id.prodMk (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  apply modified_orbit_reflected_signed_of_orbit K order ht sheet
  simpa only [orbit_sampleLaw] using
    (orbit_and_minimum_of_strong_rows K μ order brownian sheet s hBrownian).1

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
