import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Independent target height in a direct dyadic coupling

A conditional angular plan in each bin is given an independent height drawn
from its unnormalized rank interval. The mixture has the exact product target.
The plan is on the source observation and both target coordinates; source
labels with the same height can carry distinct marks.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace RiemannResearch.Analysis.DyadicRankMixture

variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]

/-- Attach a height, independently, to the target angle of a bin plan. -/
def attach (height : Measure Y) (angular : Measure (X × A)) : Measure (X × (Y × A)) :=
  (height.prod angular).map (fun p => (p.2.1, (p.1, p.2.2)))

private theorem rearrange_measurable : Measurable (fun p : Y × (X × A) =>
    (p.2.1,(p.1,p.2.2))) := by fun_prop

/-- The bin interval length weights the source marginal. -/
theorem attach_fst (height : Measure Y) (angular : Measure (X × A)) [SFinite angular] :
    (attach height angular).map Prod.fst = height univ • angular.map Prod.fst := by
  rw [attach,Measure.map_map measurable_fst rearrange_measurable]
  change (height.prod angular).map (Prod.fst ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_fst measurable_snd,Measure.map_snd_prod, Measure.map_smul]

/-- The target consists of the product of its rank interval and its angular
marginal. An empty rank interval contributes the zero measure. -/
theorem attach_snd (height : Measure Y) [SFinite height] (angular : Measure (X × A)) [SFinite angular] :
    (attach height angular).map Prod.snd = height.prod (angular.map Prod.snd) := by
  rw [attach,Measure.map_map measurable_snd rearrange_measurable]
  change (height.prod angular).map (Prod.map id Prod.snd) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id]

private theorem map_sum_family {Z Z' I : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    (m : I → Measure Z) (f : Z → Z') (hf : Measurable f) :
    (Measure.sum m).map f = Measure.sum (fun i => (m i).map f) := by
  ext s hs
  simp [Measure.map_apply hf hs, Measure.sum_apply _ hs, Measure.sum_apply _ (hf hs)]

/-- Assemble conditional plans. The input on the second marginal is the
common Haar law in the dyadic application. -/
theorem mixture_marginals {I : Type*} (height : I → Measure Y) [∀ i, SFinite (height i)]
    (angular : I → Measure (X × A)) [∀ i, SFinite (angular i)] (haar : Measure A)
    [SFinite haar] (h : ∀ i, (angular i).map Prod.snd = haar) :
    (Measure.sum fun i => attach (height i) (angular i)).map Prod.fst =
        Measure.sum (fun i => height i univ • (angular i).map Prod.fst) ∧
      (Measure.sum fun i => attach (height i) (angular i)).map Prod.snd =
        (Measure.sum height).prod haar := by
  constructor
  · rw [map_sum_family _ _ measurable_fst]
    simp_rw [attach_fst]
  · rw [map_sum_family _ _ measurable_snd,Measure.prod_sum_left]
    simp_rw [attach_snd,h]

/-- The actual (possibly repeated) rank endpoints partition uniform height.
Zero-mass bins contribute an empty interval automatically. -/
theorem rank_intervals_sum (q : ℕ → ℝ) (hq : Monotone q) (G : ℕ) :
    (∑ b ∈ Finset.range G, (volume : Measure ℝ).restrict (Ioc (q b) (q (b+1)))) =
      volume.restrict (Ioc (q 0) (q G)) := by
  induction G with
  | zero => simp
  | succ G ih =>
    have hd : Disjoint (Ioc (q 0) (q G)) (Ioc (q G) (q (G+1))) := by
      apply Set.disjoint_left.mpr
      intro x hx hx'
      exact (not_lt_of_ge hx.2) hx'.1
    have hu : Ioc (q 0) (q G) ∪ Ioc (q G) (q (G+1)) = Ioc (q 0) (q (G+1)) := by
      ext x
      simp only [mem_union,mem_Ioc]
      have h0 := hq (Nat.zero_le G)
      have h1 := hq (Nat.le_succ G)
      constructor
      · rintro (h | h)
        · exact ⟨h.1,h.2.trans h1⟩
        · exact ⟨h0.trans_lt h.1,h.2⟩
      · intro h
        by_cases hx : x ≤ q G
        · exact Or.inl ⟨h.1,hx⟩
        · exact Or.inr ⟨lt_of_not_ge hx,h.2⟩
    rw [Finset.sum_range_succ,ih,← Measure.restrict_union hd measurableSet_Ioc,hu]

end RiemannResearch.Analysis.DyadicRankMixture
