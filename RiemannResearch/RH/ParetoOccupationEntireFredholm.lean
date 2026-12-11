import RiemannResearch.RH.ParetoOccupationOperatorFredholm
import RiemannResearch.RH.ParetoOccupationGlobalLaw
import RiemannResearch.RH.SparseParetoGlobalCount
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Entire count PGF for the global occupation process -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency MellinOccupations PositiveOccupations MellinSpectralMass
open RiemannResearch.Analysis.HilbertNuclear
open RiemannResearch.Probability.EventLimit
open SparseMellin (box)

private theorem count_atoms_series {B : Set ℝ} (hB : MeasurableSet B)
    (P : Measure (Measure ℝ)) [IsProbabilityMeasure P] (z : ℂ) :
    (∫ c, z ^ count B c ∂P) = ∑' k : ℕ, (P.map (count B)).real {k} • z ^ k := by
  let ν := P.map (count B)
  have hν : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_count hB).aemeasurable
  have hg := measurable_of_countable (fun k : ℕ => z ^ k)
  rw [← integral_map (measurable_count hB).aemeasurable hg.aestronglyMeasurable]
  change (∫ k : ℕ, z ^ k ∂ν) = _
  conv_lhs => rw [← Measure.sum_smul_dirac ν]
  exact integral_sum_dirac (fun k => measure_ne_top ν {k})

/-- Count atoms have a geometric majorant for each fixed complex argument,
by convergence at any larger positive radius. -/
theorem GlobalLaw.entire_count_pgf {p : ℕ → ℝ} {hp : ∀ j, p j ∈ Icc (0 : ℝ) 1}
    {L : Measure (Measure ℝ)} (hL : GlobalLaw p hp L) {B : Set ℝ} {R : ℕ}
    (hb : B ⊆ box R) (hB : MeasurableSet B)
    (hs : Summable (fun j => p j * localMellinModeMass B j)) (z : ℂ) :
    (∫ c, z ^ count B c ∂L) =
      operatorFredholm (compression p (fun j => (hp j).1) (fun j => (hp j).2) B) (z - 1) := by
  have hprob : IsProbabilityMeasure L := hL.1
  let μ := truncation p hp
  let ν := fun n => (μ n).map (count B)
  let ρ := L.map (count B)
  have ha (k : ℕ) : Tendsto (fun n => (ν n).real {k}) atTop (𝓝 (ρ.real {k})) := by
    let r := fun c : Measure ℝ => c.restrict (box R)
    have hr : Measurable r := measurable_restriction measurableSet_Icc
    have hc : count B ∘ r = count B := by
      funext c
      simp only [Function.comp_apply, r, count, Measure.restrict_apply hB,
        Set.inter_eq_self_of_subset_left hb]
    have he (P : Measure (Measure ℝ)) :
        (P.map r).real (count B ⁻¹' {k}) = (P.map (count B)).real {k} := by
      rw [← map_measureReal_apply (measurable_count hB) (measurableSet_singleton k),
        Measure.map_map (measurable_count hB) hr, hc]
    have hl : Tendsto (fun n => ((μ n).map r).real (count B ⁻¹' {k})) atTop
        (𝓝 ((L.map r).real (count B ⁻¹' {k}))) :=
      hL.2.2.events R _ (measurable_count hB (measurableSet_singleton k))
    simp only [he] at hl
    exact hl
  let r := ‖z‖ + 1
  have hr : 0 < r := by unfold r; positivity
  have hq : ‖z‖ / r < 1 := (div_lt_one hr).mpr (by unfold r; linarith)
  let t := (∑' s, localFredholmTerm p B ((r : ℂ) - 1) s).re
  have ht : Tendsto (fun n => ∫ c, r ^ count B c ∂μ n) atTop (𝓝 t) := by
    simpa only [Function.comp_def, ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_re]
      using Complex.continuous_re.continuousAt.tendsto.comp
        (truncation_pgf_tendsto p hp hB hs (r : ℂ))
  have hi (n : ℕ) : Integrable (fun c => r ^ count B c) (μ n) := by
    unfold μ
    rw [truncation_eq_finite_schedule]
    let b := RiemannResearch.Probability.FiniteSelection.finiteSchedule p hp n
    have hi : Integrable (fun c => ((r : ℂ) ^ count B c).re) (continuum b) :=
      (pgf_integrable b hB (r : ℂ)).re
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using hi
  rw [operatorFredholm_eq_local_series _ _ _ _ hs]
  apply tendsto_nhds_unique _ (truncation_pgf_tendsto p hp hB hs z)
  simp_rw [count_atoms_series hB]
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n k => (ν n).real {k} • z ^ k)
    ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hr.le) hq).mul_left (t + 1))
    (fun k => (ha k).smul tendsto_const_nhds) ?_
  filter_upwards [ht.eventually (gt_mem_nhds (show t < t + 1 by linarith))] with n hn
  intro k
  have hm := measurable_count hB (measurableSet_singleton k)
  have hle : (ν n).real {k} * r ^ k ≤ t + 1 := by
    rw [show ν n = (μ n).map (count B) from rfl,
      map_measureReal_apply (measurable_count hB) (measurableSet_singleton k),
      ← smul_eq_mul, ← integral_indicator_const _ hm]
    refine (integral_mono ((integrable_const _).indicator hm) (hi n) ?_).trans hn.le
    intro c
    by_cases hc : count B c = k
    · simp [hc]
    · simp [hc, pow_nonneg hr.le]
  rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg, norm_pow, div_pow,
    ← mul_div_assoc, le_div_iff₀ (pow_pos hr _), mul_right_comm]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

theorem harmonic_global_entire_pgf {L : Measure (Measure ℝ)}
    (hL : GlobalLaw harmonicOccupation
      (fun j => ⟨(harmonicOccupation_pos j).le, harmonicOccupation_le_one j⟩) L)
    {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B) (z : ℂ) :
    (∫ c, z ^ count B c ∂L) = operatorFredholm (harmonicCompression B) (z - 1) := by
  have hfin : IsFiniteMeasure (frequencyMeasure.restrict B) := by
    apply isFiniteMeasure_restrict.2
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono hb)
    simp only [frequencyMeasure, box, Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
    finiteness
  exact hL.entire_count_pgf hb hB (harmonic_local_mass_summable B) z

/-- The sparse law admits the operator identity on the entire complex plane. -/
theorem GlobalLaw.sparse_pgf_operator {L : Measure (Measure ℝ)}
    (hL : GlobalLaw sparseOccupation sparseOccupation_bounds L)
    {B : Set ℝ} {R : ℕ} (hb : B ⊆ box R) (hB : MeasurableSet B) (z : ℂ) :
    (∫ c, z ^ count B c ∂L) =
      operatorFredholm (SparseMellin.compression B) (z - 1) := by
  rw [SparseMellin.operatorFredholm_eq_localFredholm hb, hL.sparse_count_pgf hb hB]

end RiemannResearch.RH.Pareto.OccupationLaw
