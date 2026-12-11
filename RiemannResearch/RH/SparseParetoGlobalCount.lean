import RiemannResearch.RH.ParetoOccupationGlobalLaw
import RiemannResearch.RH.SparseParetoCountLimit

/-!
# Sparse count laws of a single global configuration

The physical cutoff at the next selected index retains exactly the preceding
sparse features. This identifies the count law by convergence on every event.
-/

noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency
open RiemannResearch.Probability.FiniteSelection
open RiemannResearch.Probability.DPP (diagonalLaw diagonalLaw_isDPP diagonalKernel_self)
open RiemannResearch.Probability.EventLimit
open ProbabilityTheory.ContinuousProjectionDPP (windowCount)
open SparseMellin (box index index_strictMono finiteLaw limitCount mass)

private theorem sparse_bits :
    ∀ᵐ x ∂diagonalLaw sparseOccupation sparseOccupation_bounds,
      ∀ j, x j = true ↔ j ∈ Set.range index := by
  apply ae_all_iff.mpr
  intro j
  have he : diagonalLaw sparseOccupation sparseOccupation_bounds {x | x j = true} =
      ENNReal.ofReal (sparseOccupation j) := by
    have ho := (diagonalLaw_isDPP sparseOccupation sparseOccupation_bounds).occupation j
    simp only [Set.mem_ofPred_eq, diagonalKernel_self] at ho
    rw [← ho, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  by_cases hj : j ∈ Set.range index
  · simp only [hj, iff_true]
    have hm : MeasurableSet {x : Bits | x j = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply j)
    exact (mem_ae_iff_prob_eq_one hm).mpr (by simpa [sparseOccupation, hj] using he)
  · simp only [hj, iff_false]
    rw [ae_iff]
    simpa [sparseOccupation, hj] using he

private theorem sparse_component {N : ℕ} {J : Finset ℕ}
    (hJ : J.card = N) (hm : ∀ i : Fin N, index i.val ∈ J) :
    component J = (finiteLaw N).map atoms := by
  subst N
  have he : (fun i : Fin J.card => index i.val) = J.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl hm (fun _ _ hij => index_strictMono hij)
  have hf : family J = SparseMellin.features J.card := by
    funext i
    exact congrArg modeFeature (congrFun he i).symm
  unfold component labelled SparseMellin.finiteLaw
  rw [hf]

/-- No reordering of the projection law is necessary since the index sequence
is strictly increasing. This equality holds for the full configuration. -/
theorem sparse_truncation_eq (N : ℕ) :
    truncation sparseOccupation sparseOccupation_bounds (index N) = (finiteLaw N).map atoms := by
  let J := (Finset.range N).image index
  have hJ : J.card = N := by
    unfold J
    rw [Finset.card_image_of_injective _ index_strictMono.injective,
      Finset.card_range]
  have hm (i : Fin N) : index i.val ∈ J :=
    Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
  have hp : ∀ᵐ x ∂diagonalLaw sparseOccupation sparseOccupation_bounds,
      prefixSelection (index N) x = J := by
    filter_upwards [sparse_bits] with x hx
    ext j
    simp only [prefixSelection, Finset.mem_filter, Finset.mem_range, hx, J, Finset.mem_image]
    constructor
    · rintro ⟨h, k, rfl⟩
      exact ⟨k, index_strictMono.lt_iff_lt.mp h, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨index_strictMono hk, k, rfl⟩
  rw [← sparse_component hJ hm, truncation]
  apply Measure.ext
  intro A hA
  rw [mix_map_apply _ _ (measurable_prefix _) _ hA]
  calc
    _ = ∫⁻ _x, component J A ∂diagonalLaw sparseOccupation sparseOccupation_bounds := by
      apply lintegral_congr_ae
      filter_upwards [hp] with x hx
      rw [hx]
    _ = _ := by simp

variable {L : Measure (Measure ℝ)} {B : Set ℝ} {R : ℕ}

/-- The count of the global sample has the common-quantile limit law. -/
theorem GlobalLaw.sparse_count_identDistrib
    (h : GlobalLaw sparseOccupation sparseOccupation_bounds L)
    (hb : B ⊆ box R) (hB : MeasurableSet B) :
    IdentDistrib (count B) (limitCount B) L volume := by
  refine ⟨(measurable_count hB).aemeasurable,
    (SparseMellin.measurable_limitCount B).aemeasurable, ?_⟩
  let r := fun c : Measure ℝ => c.restrict (box R)
  have hr : Measurable r := measurable_restriction measurableSet_Icc
  have hc : count B ∘ r = count B := by
    funext c
    simp only [Function.comp_apply, r, count, Measure.restrict_apply hB,
      Set.inter_eq_self_of_subset_left hb]
  let μ := fun n => windowCut sparseOccupation sparseOccupation_bounds (box R) (index n)
  let ν := fun n => (finiteLaw n).map (windowCount B)
  have hp : IsProbabilityMeasure (L.map r) := h.2.2.probability R
  have hq : IsProbabilityMeasure (volume.map (limitCount B)) :=
    Measure.isProbabilityMeasure_map (SparseMellin.measurable_limitCount B).aemeasurable
  have hm (n : ℕ) : (μ n).map (count B) = ν n := by
    change ((truncation sparseOccupation sparseOccupation_bounds (index n)).map r).map (count B) = _
    rw [Measure.map_map (measurable_count hB) hr, hc, sparse_truncation_eq,
      Measure.map_map (measurable_count hB) measurable_atoms]
    have he : count B ∘ (atoms (n := n)) = windowCount B := funext (count_atoms hB)
    exact congrArg (fun f : (Fin n → ℝ) → ℕ => (finiteLaw n).map f) he
  have he : (L.map r).map (count B) = volume.map (limitCount B) := by
    refine RiemannResearch.Probability.EventLimit.map_eq (measurable_count hB) hm ?_ ?_
    · intro A hA
      exact (h.2.2.events R A hA).comp index_strictMono.tendsto_atTop
    · intro A _
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [(tendsto_sum_nat_add (mass B)).eventually (gt_mem_nhds hε)] with n hn
      rw [Real.dist_eq]
      exact (SparseMellin.count_event_bound hb hB n A).trans_lt hn
  rwa [Measure.map_map (measurable_count hB) hr, hc] at he

theorem GlobalLaw.sparse_count_pgf (h : GlobalLaw sparseOccupation sparseOccupation_bounds L)
    (hb : B ⊆ box R) (hB : MeasurableSet B) (z : ℂ) :
    (∫ c, z ^ count B c ∂L) = SparseMellin.localFredholm B (z - 1) :=
  ((h.sparse_count_identDistrib hb hB).comp
    (measurable_of_countable (fun k : ℕ => z ^ k))).integral_eq.trans
      (SparseMellin.limitCount_pgf hb hB z)

theorem GlobalLaw.sparse_count_mean (h : GlobalLaw sparseOccupation sparseOccupation_bounds L)
    (hb : B ⊆ box R) (hB : MeasurableSet B) :
    (∫ c, (count B c : ℝ) ∂L) = ∑' j, mass B j :=
  ((h.sparse_count_identDistrib hb hB).comp
    (measurable_of_countable (fun k : ℕ => (k : ℝ)))).integral_eq.trans
      (SparseMellin.limitCount_mean hb hB)

end RiemannResearch.RH.Pareto.OccupationLaw
