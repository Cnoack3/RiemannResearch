import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Probability limits with uniform error on measurable events

A bound on the discrepancy of any two cutoffs passes to the limit with
the same constant. Continuity from below is inherited by approximating
both the partial union and its limit by one fixed cutoff.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology Function
namespace RiemannResearch.Probability.EventLimit

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A vanishing uniform bound on all later event discrepancies constructs a
probability on the original measurable space and gives the same error to it. -/
theorem exists_probability (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n m, n ≤ m → ∀ s, MeasurableSet s → |(μ m).real s - (μ n).real s| ≤ b n) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      (∀ n s, MeasurableSet s → |ν.real s - (μ n).real s| ≤ b n) ∧
      ∀ s, MeasurableSet s → Tendsto (fun n => (μ n).real s) atTop (𝓝 (ν.real s)) := by
  let p := fun s : Set X => limUnder atTop (fun n => (μ n).real s)
  have hl (s : Set X) (hs : MeasurableSet s) :
      Tendsto (fun n => (μ n).real s) atTop (𝓝 (p s)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    refine cauchySeq_of_le_tendsto_0' b ?_ hb
    intro n m hnm
    rw [dist_comm, Real.dist_eq]
    exact h n m hnm s hs
  have hn (s : Set X) (hs : MeasurableSet s) : 0 ≤ p s :=
    ge_of_tendsto (hl s hs) (Eventually.of_forall fun _ => measureReal_nonneg)
  have he (n : ℕ) (s : Set X) (hs : MeasurableSet s) : |p s - (μ n).real s| ≤ b n :=
    le_of_tendsto ((hl s hs).sub_const ((μ n).real s)).abs
      ((eventually_ge_atTop n).mono fun m hnm => h n m hnm s hs)
  have hzero : ENNReal.ofReal (p ∅) = 0 := by
    have h0 : p ∅ = 0 := tendsto_nhds_unique (hl ∅ .empty) (by simp)
    simp [h0]
  have hadd : ∀ ⦃f : ℕ → Set X⦄, (∀ i, MeasurableSet (f i)) →
      Pairwise (Disjoint on f) →
      ENNReal.ofReal (p (⋃ i, f i)) = ∑' i, ENNReal.ofReal (p (f i)) := by
    intro f hf hd
    let U := fun k : ℕ => ⋃ i ∈ Finset.range k, f i
    have hU (k : ℕ) : MeasurableSet (U k) := (Finset.range k).measurableSet_biUnion fun i _ => hf i
    have hmono : Monotone U := by
      intro k l hkl x hx
      simp only [U, mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨i, hi, hxi⟩ := hx
      exact ⟨i, Finset.range_mono hkl hi, hxi⟩
    have hfull : (⋃ k, U k) = ⋃ i, f i := by
      ext x
      simp only [U, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨_, i, _, hxi⟩
        exact ⟨i, hxi⟩
      · rintro ⟨i, hxi⟩
        exact ⟨i+1, i, Finset.mem_range.mpr (Nat.lt_succ_self i), hxi⟩
    have hc : Tendsto (fun k => p (U k)) atTop (𝓝 (p (⋃ i, f i))) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨n, hn'⟩ := (hb.eventually (gt_mem_nhds (show (0:ℝ) < ε / 3 by linarith))).exists
      change b n < ε / 3 at hn'
      have ht := tendsto_measure_iUnion_atTop (μ := μ n) hmono
      rw [hfull] at ht
      have hreal : Tendsto (fun k => (μ n).real (U k)) atTop (𝓝 ((μ n).real (⋃ i, f i))) :=
        (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
      filter_upwards [Metric.tendsto_nhds.mp hreal (ε / 3) (by linarith)] with k hk
      rw [Real.dist_eq] at hk ⊢
      have h₁ := abs_le.mp (he n (U k) (hU k))
      have h₂ := abs_le.mp (he n _ (MeasurableSet.iUnion hf))
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hk).1], by linarith [(abs_lt.mp hk).2]⟩
    have hfinsum (k : ℕ) : p (U k) = ∑ i ∈ Finset.range k, p (f i) := by
      apply tendsto_nhds_unique (hl (U k) (hU k))
      have hsum := tendsto_finsetSum (Finset.range k) (fun i _ => hl (f i) (hf i))
      apply hsum.congr
      intro n
      exact (measureReal_biUnion_finset (μ := μ n) (s := Finset.range k) (f := f)
        (fun _ _ _ _ hij => hd hij) (fun i _ => hf i)).symm
    apply Eq.symm
    apply HasSum.tsum_eq
    apply (ENNReal.hasSum_iff_tendsto_nat _).mpr
    apply (ENNReal.tendsto_ofReal hc).congr
    intro k
    rw [hfinsum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn (f i) (hf i))]
  let ν := Measure.ofMeasurable (fun s _ => ENNReal.ofReal (p s)) hzero hadd
  have hν (s : Set X) (hs : MeasurableSet s) : ν.real s = p s := by
    unfold Measure.real
    rw [show ν s = ENNReal.ofReal (p s) from Measure.ofMeasurable_apply s hs,
      ENNReal.toReal_ofReal (hn s hs)]
  refine ⟨ν, isProbabilityMeasure_iff_real.mpr ?_, ?_, ?_⟩
  · rw [hν _ .univ]
    exact tendsto_nhds_unique (hl _ .univ) (by simp)
  · intro n s hs
    rw [hν s hs]
    exact he n s hs
  · intro s hs
    rw [hν s hs]
    exact hl s hs

/-- A measurable pushforward relation at every finite cutoff persists at
the limit, including between two different measurable spaces. -/
theorem map_eq {μ : ℕ → Measure X} {ν : ℕ → Measure Y} {P : Measure X} {Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {r : X → Y} (hr : Measurable r)
    (hmap : ∀ n, (μ n).map r = ν n)
    (hp : ∀ s, MeasurableSet s → Tendsto (fun n => (μ n).real s) atTop (𝓝 (P.real s)))
    (hq : ∀ s, MeasurableSet s → Tendsto (fun n => (ν n).real s) atTop (𝓝 (Q.real s))) :
    P.map r = Q := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hr hs]
  apply (measureReal_eq_measureReal_iff (measure_ne_top P _) (measure_ne_top Q _)).mp
  apply tendsto_nhds_unique (hp _ (hr hs))
  apply (hq s hs).congr
  intro n
  simp only [← hmap n, Measure.real, Measure.map_apply hr hs]

/-- Restrict a configuration, represented by its counting measure, to a window. -/
theorem measurable_restriction {B : Set X} (hB : MeasurableSet B) :
    Measurable (fun c : Measure X => c.restrict B) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.restrict_apply hs]
  exact Measure.measurable_coe (hs.inter hB)

/-- Uniform event estimates on arbitrary Borel windows give a family of
probabilities with exact consistency for every pair of nested windows. -/
theorem exists_windows {ι : Type*} (μ : ℕ → Measure (Measure X))
    [∀ n, IsProbabilityMeasure (μ n)] (W : ι → Set X) (hW : ∀ i, MeasurableSet (W i))
    (b : ι → ℕ → ℝ) (hb : ∀ i, Tendsto (b i) atTop (𝓝 0))
    (h : ∀ i n m, n ≤ m → ∀ s : Set (Measure X), MeasurableSet s →
      |((μ m).map (fun c => c.restrict (W i))).real s -
        ((μ n).map (fun c => c.restrict (W i))).real s| ≤ b i n) :
    ∃ P : ι → Measure (Measure X), (∀ i, IsProbabilityMeasure (P i)) ∧
      (∀ i n s, MeasurableSet s →
        |(P i).real s - ((μ n).map (fun c => c.restrict (W i))).real s| ≤ b i n) ∧
      (∀ i s, MeasurableSet s → Tendsto
        (fun n => ((μ n).map (fun c => c.restrict (W i))).real s) atTop (𝓝 ((P i).real s))) ∧
      ∀ i j, W i ⊆ W j → (P j).map (fun c => c.restrict (W i)) = P i := by
  let r := fun i (c : Measure X) => c.restrict (W i)
  have hr (i : ι) : Measurable (r i) := measurable_restriction (hW i)
  have hprob (i : ι) (n : ℕ) : IsProbabilityMeasure ((μ n).map (r i)) :=
    Measure.isProbabilityMeasure_map (hr i).aemeasurable
  choose P hP he hl using
    (fun i => exists_probability (fun n => (μ n).map (r i)) (b i) (hb i) (h i))
  refine ⟨P, hP, he, hl, ?_⟩
  intro i j hij
  have := hP j
  have := hP i
  refine map_eq (hr i) ?_ (hl j) (hl i)
  intro n
  have hcomp : r i ∘ r j = r i := by
    funext c
    simp only [Function.comp_apply, r, Measure.restrict_restrict (hW i),
      inter_eq_self_of_subset_left hij]
  rw [Measure.map_map (hr i) (hr j), hcomp]

end RiemannResearch.Probability.EventLimit
