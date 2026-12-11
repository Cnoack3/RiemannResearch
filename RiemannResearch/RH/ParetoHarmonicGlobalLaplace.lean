import RiemannResearch.RH.ParetoOccupationGlobalLaw
import RiemannResearch.RH.ParetoHarmonicSpatialLaplace
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Spatial Laplace identity for the global harmonic process -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations PositiveOccupations
open RiemannResearch.Probability.EventLimit
open SparseMellin (box)

private theorem bounded_event_limit {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (he : ∀ A, MeasurableSet A → Tendsto (fun n => (μ n).real A) atTop (𝓝 (ν.real A)))
    {F : X → ℝ} (hF : Measurable F) (hpos : ∀ x, 0 ≤ F x) (hle : ∀ x, F x ≤ 1) :
    Tendsto (fun n => ∫ x, F x ∂μ n) atTop (𝓝 (∫ x, F x ∂ν)) := by
  let A := fun t : ℝ => {x | t < F x}
  have h (P : Measure X) [IsProbabilityMeasure P] :
      (∫ x, F x ∂P) = ∫ t in Ioi (0 : ℝ), P.real (A t) := by
    have hi : Integrable F P := (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hpos x)] using hle x)
    exact hi.integral_eq_integral_meas_lt (ae_of_all P hpos)
  simp_rw [h]
  let D := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  apply tendsto_integral_of_dominated_convergence D
  · intro n
    have ha : Antitone (fun t => (μ n).real (A t)) := by
      intro s t hst
      exact measureReal_mono (fun x hx => lt_of_le_of_lt hst hx)
    exact ha.measurable.aestronglyMeasurable
  · exact ((integrableOn_const (μ := (volume : Measure ℝ))
      (s := Ioc 0 1) (C := (1 : ℝ)) (by simp [Real.volume_Ioc])).integrable_indicator
        measurableSet_Ioc).restrict
  · intro n
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi 0)
      measurableSet_Ioi] with t ht
    change 0 < t at ht
    change ‖(μ n).real (A t)‖ ≤ D t
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    by_cases ht1 : t ≤ 1
    · rw [show D t = 1 from Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht,ht1⟩) _]
      exact measureReal_le_one
    · have hzero : A t = ∅ := Set.eq_empty_of_forall_notMem
        (fun x hx => ht1 ((show t < F x from hx).le.trans (hle x)))
      rw [hzero,show D t = 0 from Set.indicator_of_notMem
        (show t ∉ Ioc (0 : ℝ) 1 from fun h => ht1 h.2) _]
      simp
  · exact ae_of_all _ fun t => he (A t) (measurableSet_lt measurable_const hF)

/-- The Fredholm series gives the transform of the actual global law.
Only spatial support is restricted, with no upper bound on the test. -/
theorem harmonic_global_laplace {L : Measure (Measure ℝ)}
    (hL : GlobalLaw harmonicOccupation
      (fun j => ⟨(harmonicOccupation_pos j).le, harmonicOccupation_le_one j⟩) L)
    {f : ℝ → ℝ≥0} (hf : Measurable f) (n : ℕ) (hsupp : ∀ t ∉ box n, f t = 0) :
    (∫ c, spatialLaplace f c ∂L) =
      ∑' s : Finset ℕ, (∏ j ∈ s, harmonicOccupation j) •
        spatialMinor (fun t => ((Real.exp (-(f t : ℝ))-1 : ℝ) : ℂ)) s := by
  have hprob : IsProbabilityMeasure L := hL.1
  have hb : MeasurableSet (box n) := measurableSet_Icc
  have hfin : IsFiniteMeasure (frequencyMeasure.restrict (box n)) := by
    apply isFiniteMeasure_restrict.2
    simp only [frequencyMeasure, box, Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
    finiteness
  let F := fun c => ‖spatialLaplace f c‖
  have hm : Measurable F := (measurable_spatialLaplace hf).norm
  have hle (c : Measure ℝ) : F c ≤ 1 := by
    unfold F spatialLaplace
    split
    · simp
    · rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hclip (c : Measure ℝ) : F (c.restrict (box n)) = F c := by
    have hi : (∫⁻ t, (f t : ℝ≥0∞) ∂c.restrict (box n)) = ∫⁻ t, (f t : ℝ≥0∞) ∂c := by
      rw [← lintegral_indicator hb]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ box n
      · simp [ht]
      · simp [ht,hsupp t ht]
    simp only [F,spatialLaplace,hi]
  let r := fun c : Measure ℝ => c.restrict (box n)
  have hr : Measurable r := measurable_restriction hb
  have he (P : Measure (Measure ℝ)) :
      (∫ c, spatialLaplace f c ∂P) = Complex.ofReal (∫ c, F c ∂P.map r) := by
    rw [integral_map hr.aemeasurable hm.aestronglyMeasurable,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [] with c
    change spatialLaplace f c = (F (c.restrict (box n)) : ℂ)
    rw [hclip]
    unfold F spatialLaplace
    split
    · simp
    · rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hmp (N : ℕ) : IsProbabilityMeasure ((harmonicCut N).map r) :=
    Measure.isProbabilityMeasure_map hr.aemeasurable
  have hlp : IsProbabilityMeasure (L.map r) := Measure.isProbabilityMeasure_map hr.aemeasurable
  have ht := bounded_event_limit (fun N => (harmonicCut N).map r) (L.map r)
    (hL.2.2.events n) hm (fun c => norm_nonneg _) hle
  apply tendsto_nhds_unique _ (harmonic_cut_spatial_laplace_tendsto hb hf hsupp)
  simp_rw [he]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp ht

end RiemannResearch.RH.Pareto.OccupationLaw
