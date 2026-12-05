import RiemannResearch.Analysis.JointStopLossRamps
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Joint stop-gap comparisons for the indexed zeta-zero law

Products of bounded put spreads on the same finite vector determine its
weak limit. The dense grids below remove the atoms of the candidate
coordinate marginals. At the end, the empirical vectors are obtained at
exact inverse ranks of the complete signed prime count. The remaining
arithmetic input is convergence of these joint averages.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.JointStopLossRamps

variable {d : ℕ}

def orthant (q : Fin d → ℝ) : Set (Fin d → ℝ) := {x | ∀ i, x i ≤ q i}

lemma measurableSet_orthant (q : Fin d → ℝ) : MeasurableSet (orthant q) := by
  have he : orthant q = ⋂ i : Fin d, {x : Fin d → ℝ | x i ≤ q i} := by
    ext x
    simp [orthant]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const

lemma box_indicator (q : Fin d → ℝ) :
    box q = (orthant q).indicator (fun _ => (1 : ℝ)) := by
  classical
  funext x
  by_cases hx : ∀ i, x i ≤ q i <;> simp [box, orthant, Set.indicator_apply, hx]

lemma integral_box (ν : ProbabilityMeasure (Fin d → ℝ)) (q : Fin d → ℝ) :
    (∫ x, box q x ∂(ν : Measure (Fin d → ℝ))) = (ν : Measure (Fin d → ℝ)).real (orthant q) := by
  rw [box_indicator]
  change (∫ x, (orthant q).indicator (1 : (Fin d → ℝ) → ℝ) x ∂(ν : Measure (Fin d → ℝ))) = _
  exact integral_indicator_one (μ := (ν : Measure (Fin d → ℝ))) (measurableSet_orthant q)

lemma box_norm_le (q x : Fin d → ℝ) : ‖box q x‖ ≤ 1 := by
  classical
  by_cases hx : ∀ i, x i ≤ q i <;> simp [box, hx]

lemma integrable_box (ν : ProbabilityMeasure (Fin d → ℝ)) (q : Fin d → ℝ) :
    Integrable (box q) (ν : Measure (Fin d → ℝ)) := by
  rw [box_indicator]
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_orthant q)

lemma integrable_joint (ν : ProbabilityMeasure (Fin d → ℝ)) (q : Fin d → ℝ)
    {h : ℝ} (hh : 0 < h) : Integrable (joint q h) (ν : Measure (Fin d → ℝ)) := by
  have hcont : Continuous (joint q h) := by unfold joint ramp; fun_prop
  apply (integrable_const (μ := (ν : Measure (Fin d → ℝ))) (1 : ℝ)).mono' hcont.aestronglyMeasurable
  apply ae_of_all
  intro x
  have hz : 0 ≤ joint q h x := Finset.prod_nonneg fun _ _ => ramp_nonneg _ _ hh
  rw [Real.norm_eq_abs, abs_of_nonneg hz]
  exact (joint_range q x hh).2

/-- The coordinate levels carrying positive mass form a countable set. -/
lemma countable_bad_levels (ν : ProbabilityMeasure (Fin d → ℝ)) (i : Fin d) :
    Set.Countable {t : ℝ | 0 < (ν : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = t}} :=
  Measure.countable_meas_level_set_pos (μ := (ν : Measure (Fin d → ℝ)))
    (show Measurable (fun x : Fin d → ℝ => x i) from measurable_pi_apply i)

lemma dense_good_levels (ν : ProbabilityMeasure (Fin d → ℝ)) (i : Fin d) :
    Dense {t : ℝ | (ν : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = t} = 0} := by
  have he : {t : ℝ | (ν : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = t} = 0} =
      {t : ℝ | 0 < (ν : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = t}}ᶜ := by
    ext t
    simp only [mem_compl_iff, mem_setOf_eq, not_lt, nonpos_iff_eq_zero]
  rw [he]
  exact (countable_bad_levels ν i).dense_compl ℝ

/-- At a vector of coordinate levels carrying no mass, the model lower-orthant
CDF is continuous in the full threshold vector. -/
lemma cdf_continuousAt_good (ν : ProbabilityMeasure (Fin d → ℝ)) (q : Fin d → ℝ)
    (hq : ∀ i : Fin d, (ν : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = q i} = 0) :
    ContinuousAt (fun a => (ν : Measure (Fin d → ℝ)).real (orthant a)) q := by
  have hae (i : Fin d) : ∀ᵐ x ∂(ν : Measure (Fin d → ℝ)), x i ≠ q i := by
    simpa only [ae_iff, not_not] using hq i
  have hlim : ∀ᵐ x ∂(ν : Measure (Fin d → ℝ)), Tendsto (fun a => box a x) (𝓝 q) (𝓝 (box q x)) := by
    filter_upwards [ae_all_iff.2 hae] with x hx
    have hi (i : Fin d) : ∀ᶠ a : Fin d → ℝ in 𝓝 q, (x i ≤ a i) ↔ x i ≤ q i := by
      have hc := (continuous_apply i : Continuous (fun a : Fin d → ℝ => a i)).tendsto q
      rcases lt_or_gt_of_ne (hx i) with hl | hr
      · filter_upwards [hc.eventually (lt_mem_nhds hl)] with a ha
        exact iff_of_true ha.le hl.le
      · filter_upwards [hc.eventually (gt_mem_nhds hr)] with a ha
        exact iff_of_false (not_le_of_gt ha) (not_le_of_gt hr)
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_all.mpr hi] with a ha
    classical
    simp only [box, forall_congr' ha]
  have hInt := tendsto_integral_filter_of_dominated_convergence
    (μ := (ν : Measure (Fin d → ℝ))) (F := fun a x => box a x) (f := box q)
    (fun _ => (1:ℝ)) (.of_forall fun a => (integrable_box ν a).aestronglyMeasurable)
    (.of_forall fun a => ae_of_all _ (box_norm_le a)) (integrable_const _) hlim
  simpa only [ContinuousAt, integral_box] using hInt

lemma model_mean_bounds (ν : ProbabilityMeasure (Fin d → ℝ)) (q : Fin d → ℝ)
    {h : ℝ} (hh : 0 < h) :
    (ν : Measure (Fin d → ℝ)).real (orthant q) ≤ (∫ x, joint q h x ∂(ν : Measure (Fin d → ℝ))) ∧
      (∫ x, joint q h x ∂(ν : Measure (Fin d → ℝ))) ≤ (ν : Measure (Fin d → ℝ)).real (orthant (shift q h)) := by
  rw [← integral_box ν q, ← integral_box ν (shift q h)]
  exact ⟨integral_mono (integrable_box ν q) (integrable_joint ν q hh)
      (fun x => (box_le_joint_le_box q x hh).1),
    integral_mono (integrable_joint ν q hh) (integrable_box ν _)
      (fun x => (box_le_joint_le_box q x hh).2)⟩

/-- Uniform roots 0 through N-1, using the same observation for every coordinate.
All joint put-spread comparison limits in hcompare are arithmetic inputs. -/
theorem average_box_tendsto_good (X : ℕ → ℕ → Fin d → ℝ)
    (ν : ProbabilityMeasure (Fin d → ℝ)) (q : Fin d → ℝ)
    (hq : ∀ i : Fin d, (ν : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = q i} = 0)
    (hcompare : ∀ (a : Fin d → ℝ) (h : ℝ), 0 < h →
      Tendsto (fun N => average N (X N) (joint a h)) atTop (𝓝 (∫ x, joint a h x ∂(ν : Measure (Fin d → ℝ))))) :
    Tendsto (fun N => average N (X N) (box q)) atTop (𝓝 ((ν : Measure (Fin d → ℝ)).real (orthant q))) :=
  cdf_tendsto_of_joint_put_spreads X _ _ q hcompare
    (fun a _ hh => model_mean_bounds ν a hh)
    (diagonalContinuity_of_continuousAt (cdf_continuousAt_good ν q hq))

/-- Arbitrary probability laws satisfy the same lower-orthant conclusion.
Every product integral uses a single draw from the indicated law. -/
theorem law_orthant_tendsto_good (μs : ℕ → ProbabilityMeasure (Fin d → ℝ))
    (ν : ProbabilityMeasure (Fin d → ℝ)) (q : Fin d → ℝ)
    (hq : ∀ i, (ν : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = q i} = 0)
    (hcompare : ∀ (a : Fin d → ℝ) (h : ℝ), 0 < h → Tendsto
      (fun N => ∫ x, joint a h x ∂(μs N : Measure (Fin d → ℝ))) atTop (𝓝 (∫ x, joint a h x ∂(ν : Measure (Fin d → ℝ))))) :
    Tendsto (fun N => (μs N : Measure (Fin d → ℝ)).real (orthant q))
      atTop (𝓝 ((ν : Measure (Fin d → ℝ)).real (orthant q))) := by
  let F := fun a : Fin d → ℝ => (ν : Measure (Fin d → ℝ)).real (orthant a)
  have hc : DiagonalContinuity F q :=
    diagonalContinuity_of_continuousAt (cdf_continuousAt_good ν q hq)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h, hh, hlo, hhi⟩ := hc ε hε
  have lo : F q - ε < ∫ x, joint (shift q (-h)) h x ∂(ν : Measure (Fin d → ℝ)) :=
    hlo.trans_le (model_mean_bounds ν (shift q (-h)) hh).1
  have hi : (∫ x, joint q h x ∂(ν : Measure (Fin d → ℝ))) < F q + ε :=
    (model_mean_bounds ν q hh).2.trans_lt hhi
  filter_upwards [(hcompare (shift q (-h)) h hh).eventually (lt_mem_nhds lo),
    (hcompare q h hh).eventually (gt_mem_nhds hi)] with N hNlo hNhi
  change F q - ε < ∫ x, joint (shift q (-h)) h x ∂(μs N : Measure (Fin d → ℝ)) at hNlo
  change (∫ x, joint q h x ∂(μs N : Measure (Fin d → ℝ))) < F q + ε at hNhi
  have back : shift (shift q (-h)) h = q := by funext i; simp [shift]
  have hmid := (model_mean_bounds (μs N) (shift q (-h)) hh).2
  rw [back] at hmid
  have hmid' := (model_mean_bounds (μs N) q hh).1
  change dist ((μs N : Measure (Fin d → ℝ)).real (orthant q)) (F q) < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hmid], by linarith [hmid']⟩

private theorem box_from_orthants {d : ℕ} (D : Fin d → Set ℝ)
    (μ : ℕ → ProbabilityMeasure (Fin d → ℝ)) (ν : ProbabilityMeasure (Fin d → ℝ))
    (H : ∀ q : Fin d → ℝ, (∀ i, q i ∈ D i) → Tendsto
      (fun n => (μ n : Measure _).real (Iic q)) atTop (𝓝 ((ν : Measure (Fin d → ℝ)).real (Iic q))))
    (a b : Fin d → ℝ) (ha : ∀ i, a i ∈ D i) (hb : ∀ i, b i ∈ D i) (hab : ∀ i, a i ≤ b i) :
    Tendsto (fun n => (μ n : Measure _).real (univ.pi fun i => Ioc (a i) (b i))) atTop
      (𝓝 ((ν : Measure (Fin d → ℝ)).real (univ.pi fun i => Ioc (a i) (b i)))) := by
  classical
  let S : Set (Set (Fin d → ℝ)) := {s | ∃ q : Fin d → ℝ, (∀ i, q i ∈ D i) ∧ Iic q = s}
  have hs : IsPiSystem S := by
    rintro _ ⟨q,hq,rfl⟩ _ ⟨v,hv,rfl⟩ _
    refine ⟨q ⊓ v, fun i => ?_, Iic_inter_Iic.symm⟩
    change min (q i) (v i) ∈ D i
    rcases le_total (q i) (v i) with h | h
    · simpa [min_eq_left h] using hq i
    · simpa [min_eq_right h] using hv i
  have hmeas : ∀ s ∈ S, MeasurableSet s := by
    rintro _ ⟨q, -, rfl⟩
    rw [← pi_univ_Iic q]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Iic
  have H' : ∀ s ∈ S, Tendsto (fun n => (μ n : Measure _).real s) atTop
      (𝓝 ((ν : Measure (Fin d → ℝ)).real s)) := by
    rintro _ ⟨q,hq,rfl⟩
    exact H q hq
  let V (i : Fin d) : Set (Fin d → ℝ) := Iic b ∩ {x | x i ≤ a i}
  have hVS (i : Fin d) : V i ∈ S := by
    refine ⟨Function.update b i (a i), fun j => ?_, ?_⟩
    · by_cases he : j = i
      · subst j
        simpa using ha i
      · simpa [Function.update_of_ne he] using hb j
    · ext x
      change (∀ j, x j ≤ Function.update b i (a i) j) ↔ (x ≤ b ∧ x i ≤ a i)
      constructor
      · intro h
        refine ⟨fun j => ?_, by simpa using h i⟩
        by_cases he : j = i
        · subst j
          exact (show x i ≤ a i by simpa using h i).trans (hab i)
        · simpa [Function.update_of_ne he] using h j
      · rintro ⟨hx,hai⟩ j
        by_cases he : j = i
        · subst j
          simpa using hai
        · simpa [Function.update_of_ne he] using hx j
  let t : Finset (Set (Fin d → ℝ)) := Finset.univ.image V
  have ht : ∀ s ∈ t, s ∈ S := by
    intro s h
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h
    exact hVS i
  have htU : (⋃ s ∈ t, s) = ⋃ i, V i := by simp [t]
  have hU := hs.tendsto_measureReal_biUnion (μ := fun n => (μ n : Measure _))
    (ν := (ν : Measure (Fin d → ℝ))) ht hmeas H'
  rw [htU] at hU
  have hsub : (⋃ i, V i) ⊆ Iic b := iUnion_subset fun _ => inter_subset_left
  have hmU : MeasurableSet (⋃ i, V i) := MeasurableSet.iUnion fun i => hmeas _ (hVS i)
  have he : (univ.pi fun i => Ioc (a i) (b i)) = Iic b \ ⋃ i, V i := by
    ext x
    change (∀ i, i ∈ (univ : Set (Fin d)) → a i < x i ∧ x i ≤ b i) ↔
      (x ≤ b ∧ x ∉ ⋃ i, V i)
    simp only [mem_univ, forall_const, mem_iUnion, not_exists]
    constructor
    · intro hx
      exact ⟨fun i => (hx i).2, fun i hi => (not_le_of_gt (hx i).1) hi.2⟩
    · rintro ⟨hx,hn⟩ i
      exact ⟨lt_of_not_ge (fun h => hn i ⟨hx,h⟩), hx i⟩
  have hd (m : ProbabilityMeasure (Fin d → ℝ)) :
      (m : Measure _).real (univ.pi fun i => Ioc (a i) (b i)) =
        (m : Measure _).real (Iic b) - (m : Measure _).real (⋃ i, V i) := by
    rw [he, measureReal_sdiff hsub hmU (measure_ne_top _ _)]
  simp only [hd]
  exact (H b hb).sub hU

/-- Lower-orthant probabilities on a product of dense grids determine weak
convergence. Each coordinate can omit its own exceptional thresholds. -/
theorem weak_of_dense_orthants {d : ℕ} (D : Fin d → Set ℝ) (hD : ∀ i, Dense (D i))
    (μ : ℕ → ProbabilityMeasure (Fin d → ℝ)) (ν : ProbabilityMeasure (Fin d → ℝ))
    (H : ∀ q : Fin d → ℝ, (∀ i, q i ∈ D i) → Tendsto
      (fun n => (μ n : Measure _).real (Iic q)) atTop (𝓝 ((ν : Measure (Fin d → ℝ)).real (Iic q)))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  let C (i : Fin d) : Set (Set ℝ) := {s | ∃ a ∈ D i, ∃ b ∈ D i, a < b ∧ Ioc a b = s}
  have hR := IsPiSystem.pi (C := C) (fun i => isPiSystem_Ioc_mem (D i) (D i))
  apply hR.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨s,hs,rfl⟩
    apply MeasurableSet.univ_pi
    intro i
    obtain ⟨a,-,b,-,-,he⟩ := hs i (mem_univ i)
    rw [← he]
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨ε,hε,hball⟩ : ∃ ε > 0, Metric.ball x ε ⊆ u := Metric.isOpen_iff.mp hu x hx
    choose a ha hax using fun i : Fin d => (hD i).exists_between
      (show x i - ε < x i by linarith)
    choose b hb hxb using fun i : Fin d => (hD i).exists_between
      (show x i < x i + ε by linarith)
    let s := fun i : Fin d => Ioc (a i) (b i)
    refine ⟨univ.pi s, ⟨s, ?_, rfl⟩, ?_, ?_⟩
    · intro i _
      exact ⟨a i, ha i, b i, hb i, (hax i).2.trans (hxb i).1, rfl⟩
    · exact set_pi_mem_nhds finite_univ (fun i _ => Ioc_mem_nhds (hax i).2 (hxb i).1)
    · intro y hy
      apply hball
      apply (dist_pi_lt_iff hε).mpr
      intro i
      have Hyi : a i < y i ∧ y i ≤ b i := hy i (mem_univ i)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(hax i).1,(hxb i).2,Hyi.1,Hyi.2]
  · rintro _ ⟨s,hs,rfl⟩
    have Hs (i : Fin d) : ∃ a ∈ D i, ∃ b ∈ D i, a < b ∧ Ioc a b = s i :=
      hs i (mem_univ i)
    choose a ha b hb hab he using Hs
    have heq : s = fun i => Ioc (a i) (b i) := funext fun i => (he i).symm
    rw [heq]
    simpa using box_from_orthants D μ ν H a b ha hb (fun i => (hab i).le)


/-- The products of clipped put spreads determine weak limits in any
finite dimension, without density or atomlessness assumptions on the model. -/
theorem tendsto_iff_joint_put_means (μs : ℕ → ProbabilityMeasure (Fin d → ℝ))
    (ν : ProbabilityMeasure (Fin d → ℝ)) :
    Tendsto μs atTop (𝓝 ν) ↔ ∀ (q : Fin d → ℝ) (h : ℝ), 0 < h → Tendsto
      (fun N => ∫ x, joint q h x ∂(μs N : Measure (Fin d → ℝ))) atTop (𝓝 (∫ x, joint q h x ∂(ν : Measure (Fin d → ℝ)))) := by
  constructor
  · intro h q t ht
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp h (jointBCF q ht)
  · intro hc
    apply weak_of_dense_orthants (fun i => {t : ℝ | (ν : Measure (Fin d → ℝ)) {x : Fin d → ℝ | x i = t} = 0})
      (dense_good_levels ν) μs ν
    intro q hq
    exact law_orthant_tendsto_good μs ν q hq hc

open ThreePrimeFirstGap ActualZeroOrdinate AriasRodgersSpacing AriasRodgersPrimeRanks in
/-- Exact reformulation of Theorem 2(iv) for a supplied forward process P
by bounded joint stop-gap tests on the actual signed prime inverse ranks. -/
theorem conditionIV_iff_prime_stopGap_means {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔ ∀ k (q : Fin (k+1) → ℝ) h, 0 < h →
      Tendsto (fun N => average (N+1) (contourBlock A k) (joint q h)) atTop
        (𝓝 (∫ y, joint q h (projectBlock k y) ∂P)) := by
  constructor
  · intro hi k q h hh
    exact mean_joint_contour_of_conditionIV hA hb hi k q hh
  · intro hcompare
    rw [conditionIV_iff_blocks]
    intro k
    let Q := P.map (continuous_projectBlock k).measurable.aemeasurable
    let X := contourBlock A k
    have hw : Tendsto (fun N => labelLaw N X) atTop (𝓝 Q) := by
      apply (tendsto_iff_joint_put_means _ Q).mpr
      intro q h hh
      have htarget : (∫ x, joint q h x ∂Q) = ∫ y, joint q h (projectBlock k y) ∂P := by
        exact integral_map (continuous_projectBlock k).measurable.aemeasurable
          (jointBCF q hh).continuous.aestronglyMeasurable
      rw [htarget]
      apply (hcompare k q h hh).congr
      intro N
      simpa only [UniformLabels.law, Nat.add_sub_cancel, average, X] using
        (UniformLabels.integral_law (N+1) (Nat.zero_lt_succ N) (contourBlock A k)
          (joint q h) (jointBCF q hh).continuous.measurable).symm
    have he : contourBlock A k = fun j i => positions j i.val := funext (contourBlock_eq hA hb k)
    simpa only [X, Q, he] using hw

open ThreePrimeFirstGap ActualZeroOrdinate AriasRodgersSpacing AriasRodgersPrimeRanks

/-- The stop-gap tests of the complete prime count at the paper's uniform ranks. -/
def PrimeStopGapComparison (A : ℝ) (P : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  ∀ k (q : Fin (k+1) → ℝ) h, 0 < h →
    Tendsto (fun N => average (N+1) (contourBlock A k) (joint q h)) atTop
      (𝓝 (∫ y, joint q h (projectBlock k y) ∂P))

/-- Taking P to be the law of the ordered positive sine Palm points gives
precisely the spacing hypothesis in Arias de Reyna and Rodgers §5.2. -/
theorem gueSpacings_iff_primeStopGap {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {P : ProbabilityMeasure (ℕ → ℝ)} (hP : SinePalmForwardLaw P) :
    GUESpacings P ↔ PrimeStopGapComparison A P :=
  (gueSpacings_iff_conditionIV hP).trans (conditionIV_iff_prime_stopGap_means hA hb P)

theorem simpleCritical_density_of_primeStopGap {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {P : ProbabilityMeasure (ℕ → ℝ)} (hP : SinePalmForwardLaw P)
    (hc : PrimeStopGapComparison A P) :
    Tendsto (fun T : ℝ => (ActualZeroCollisionCertificate.simpleCriticalCount T : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  simpleCritical_density_of_conditionIV hP ((conditionIV_iff_prime_stopGap_means hA hb P).2 hc)

/-- Removing the entire prefix through any fixed height H leaves every
limiting indexed block law unchanged. It also removes a certified prefix. -/
theorem conditionIV_iff_beyond_fixed_height {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (P : ProbabilityMeasure (ℕ → ℝ)) (H : ℝ) :
    ConditionIV P ↔ ∀ k, Tendsto (fun N => labelLaw N
      (fun j => contourBlock A k (j + Ncount 0 H))) atTop
        (𝓝 (P.map (continuous_projectBlock k).measurable.aemeasurable)) := by
  rw [conditionIV_iff_blocks]
  apply forall_congr'
  intro k
  have he : contourBlock A k = fun j i => positions j i.val := funext (contourBlock_eq hA hb k)
  have hs := UniformLabels.shift_iff (M := fun N : ℕ => N+1)
    (fun (_ : ℕ) j => contourBlock A k j) (Ncount 0 H)
    (a := P.map (continuous_projectBlock k).measurable.aemeasurable) (tendsto_add_atTop_nat 1)
  simpa only [UniformLabels.law, Nat.add_sub_cancel, he] using hs.symm

#print axioms gueSpacings_iff_primeStopGap
#print axioms conditionIV_iff_beyond_fixed_height

#print axioms tendsto_iff_joint_put_means
#print axioms conditionIV_iff_prime_stopGap_means

end RiemannResearch.Analysis.JointStopLossRamps
