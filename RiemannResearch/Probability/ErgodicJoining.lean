import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences

/-! An ergodic gap shift has only product joinings with a fixed coordinate.
The proof restricts to a first-coordinate event and uses extremality of the
ergodic marginal, as in Mathlib.Dynamics.Ergodic.Extreme. -/
open Set Function MeasureTheory
namespace RiemannResearch.Probability.ErgodicJoining

theorem eq_prod_of_invariant {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    (P : ProbabilityMeasure (E × G)) (a : ProbabilityMeasure E) (b : ProbabilityMeasure G)
    (s : G → G) (he : Ergodic s (b : Measure G))
    (hf : Measure.map Prod.fst (P : Measure (E × G)) = a)
    (hg : Measure.map Prod.snd (P : Measure (E × G)) = b)
    (hi : MeasurePreserving (fun x : E × G => (x.1, s x.2)) (P : Measure (E × G)) P) :
    P = a.prod b := by
  let : IsProbabilityMeasure (P : Measure (E × G)) := P.2
  let : IsProbabilityMeasure (a : Measure E) := a.2
  let : IsProbabilityMeasure (b : Measure G) := b.2
  apply Subtype.ext
  change (P : Measure (E × G)) = (a : Measure E).prod (b : Measure G)
  apply Measure.ext_prod
  intro A B hA hB
  let v : Measure G := Measure.map Prod.snd ((P : Measure (E × G)).restrict (Prod.fst ⁻¹' A))
  let : IsFiniteMeasure v := by dsimp [v]; infer_instance
  have hv (D : Set G) (hD : MeasurableSet D) : v D = (P : Measure (E × G)) (A ×ˢ D) := by
    rw [show v D = _ from Measure.map_apply measurable_snd hD, Measure.restrict_apply (measurable_snd hD)]
    congr 1
    ext z
    simp [and_comm]
  have hvle : v ≤ (b : Measure G) := by
    apply Measure.le_iff.mpr
    intro D hD
    rw [hv D hD, ← hg, Measure.map_apply measurable_snd hD]
    exact measure_mono fun z hz => hz.2
  have hvp : MeasurePreserving s v v := by
    refine ⟨he.measurable, Measure.ext fun D hD => ?_⟩
    rw [Measure.map_apply he.measurable hD, hv _ (he.measurable hD), hv D hD]
    exact hi.measure_preimage (hA.prod hD).nullMeasurableSet
  obtain ⟨c,hc⟩ := he.eq_smul_of_absolutelyContinuous hvp hvle.absolutelyContinuous
  have hmass : c = (a : Measure E) A := by
    have hm := hv univ MeasurableSet.univ
    rw [hc] at hm
    simpa [← hf, Measure.map_apply measurable_fst hA, Set.prod_univ] using hm
  rw [← hv B hB, hc, Measure.smul_apply, hmass, smul_eq_mul]
  exact (Measure.prod_prod A B).symm

section WeakLimits
open Filter Topology

private theorem tight_of_tendsto {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → ProbabilityMeasure X} {a : ProbabilityMeasure X}
    (h : Tendsto ν atTop (𝓝 a)) :
    IsTightMeasureSet {((p : ProbabilityMeasure X) : Measure X) | p ∈ range ν} := by
  apply isTightMeasureSet_of_isCompact_closure
  exact h.isCompact_insert_range.closure_of_subset (subset_insert _ _)

/-- Tight marginals and an invariant joining on every convergent subsequence
force weak convergence to the product with the ergodic marginal. -/
theorem tendsto_prod_of_invariant_limits {E G I : Type*}
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace G] [CompleteSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {l : Filter I} [l.IsCountablyGenerated] (μ : I → ProbabilityMeasure (E × G))
    (a : ProbabilityMeasure E) (b : ProbabilityMeasure G) (s : G → G)
    (he : Ergodic s (b : Measure G))
    (hf : Tendsto (fun i => (μ i).map measurable_fst.aemeasurable) l (𝓝 a))
    (hg : Tendsto (fun i => (μ i).map measurable_snd.aemeasurable) l (𝓝 b))
    (hi : ∀ (u : ℕ → I) (ν : ProbabilityMeasure (E × G)), Tendsto u atTop l →
      Tendsto (μ ∘ u) atTop (𝓝 ν) →
      MeasurePreserving (fun z : E × G => (z.1, s z.2)) (ν : Measure (E × G)) ν) :
    Tendsto μ l (𝓝 (a.prod b)) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  let v := μ ∘ u
  have hf' := tight_of_tendsto (hf.comp hu)
  have hg' := tight_of_tendsto (hg.comp hu)
  have hc : IsCompact (closure (range v)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk
    · apply hf'.subset
      rintro _ ⟨_, ⟨_, ⟨i,rfl⟩,rfl⟩, rfl⟩
      exact ⟨_, ⟨i,rfl⟩, rfl⟩
    · apply hg'.subset
      rintro _ ⟨_, ⟨_, ⟨i,rfl⟩,rfl⟩, rfl⟩
      exact ⟨_, ⟨i,rfl⟩, rfl⟩
  obtain ⟨ν, _, k, hk, hv⟩ := hc.tendsto_subseq (fun i => subset_closure (mem_range_self i))
  have hku := hu.comp hk.tendsto_atTop
  have hfix := hi (u ∘ k) ν hku hv
  have ha := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hv continuous_fst) (hf.comp hku)
  have hb := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hv continuous_snd) (hg.comp hku)
  have eq := eq_prod_of_invariant ν a b s he
    (congrArg (fun p : ProbabilityMeasure E => (p : Measure E)) ha)
    (congrArg (fun p : ProbabilityMeasure G => (p : Measure G)) hb) hfix
  exact ⟨k,eq ▸ hv⟩

end WeakLimits

end RiemannResearch.Probability.ErgodicJoining
