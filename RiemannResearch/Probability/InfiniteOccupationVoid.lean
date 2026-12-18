import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Infinite occupation voids

Source: Continuum determinantal laws for Pareto occupations, RH edition,
p. i. The infinite-product step needs only independence of the inactive
events and a measurable description of the void. No trace bound is used
in this step.
-/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
namespace RiemannResearch.Probability.DPP

theorem inactive_product {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (E : ι → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E μ) :
    HasProd (fun i => μ (E i)) (μ (⋂ i, E i)) := by
  classical
  let S (s : Finset ι) := ⋂ i ∈ s, E i
  have hs (s : Finset ι) : NullMeasurableSet (S s) μ :=
    (MeasurableSet.biInter s.countable_toSet (fun i _ => hm i)).nullMeasurableSet
  have ha : Antitone S := by
    intro a b hab x hx
    exact Set.mem_iInter₂.mpr (fun i ha => Set.mem_iInter₂.mp hx i (hab ha))
  have he : (⋂ s, S s) = ⋂ i, E i := by
    ext x
    simp only [S, Set.mem_iInter]
    exact ⟨fun h i => h {i} i (by simp), fun h _ i _ => h i⟩
  have ht := tendsto_measure_iInter_atTop hs ha ⟨∅, measure_ne_top μ _⟩
  rw [he] at ht
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, μ (E i)) atTop _
  exact ht.congr' (Eventually.of_forall fun s => hi.meas_biInter s)

theorem void_probability {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (E : ι → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E μ)
    (θ : ι → ℝ≥0∞) (hp : ∀ i, μ (E i) = 1 - θ i)
    (V : Set Ω) (hv : V =ᵐ[μ] ⋂ i, E i) :
    μ V = ∏' i, (1 - θ i) := by
  rw [measure_congr hv, ← (inactive_product E hm hi).tprod_eq]
  simp_rw [hp]

/-- info: 'RiemannResearch.Probability.DPP.void_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms void_probability

end RiemannResearch.Probability.DPP
