/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A finite crossing estimate for standard Brownian mesh interpolation

Split a crossing on a finite time grid by its first crossing time. The
future increment is independent of the past and is nonnegative with
probability at least one half, including when the remaining time is zero.
This gives the maximal bound needed for the Brownian bridge interpolation.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Classical
namespace RiemannResearch.Analysis.BrownianFiniteCrossing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem gaussian_nonnegative_half (v : ℝ≥0) : 1/2 ≤ (gaussianReal 0 v).real (Ici (0:ℝ)) := by
  let ν := gaussianReal 0 v
  have he : ν.real (Iic (0:ℝ)) = ν.real (Ici (0:ℝ)) := by
    have hs : (fun x : ℝ => -x) ⁻¹' Ici (0:ℝ) = Iic 0 := by ext x; simp
    rw [← hs,← map_measureReal_apply measurable_neg measurableSet_Ici]
    simp [ν,gaussianReal_map_neg]
  have hu : Iic (0:ℝ) ∪ Ici 0 = univ := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ici,mem_univ,iff_true]
    exact le_total _ _
  have hb := measureReal_union_le (μ:=ν) (Iic (0:ℝ)) (Ici 0)
  rw [hu,probReal_univ,he] at hb
  linarith

def firstAt (B : ℝ≥0 → Ω → ℝ) (s : Finset ℝ≥0) (u : ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | u < B t ω ∧ ∀ j ∈ s, j < t → B j ω ≤ u}

theorem firstAt_pairwise (B : ℝ≥0 → Ω → ℝ) (s : Finset ℝ≥0) (u : ℝ) :
    PairwiseDisjoint (s : Set ℝ≥0) (firstAt B s u) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro ω a b
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt.mpr (b.2 i hi h)) a.1
  · exact (not_lt.mpr (a.2 j hj h)) b.1

theorem union_firstAt (B : ℝ≥0 → Ω → ℝ) (s : Finset ℝ≥0) (u : ℝ) :
    (⋃ t ∈ s, firstAt B s u t) = ⋃ t ∈ s, {ω | u < B t ω} := by
  ext ω
  simp only [mem_iUnion,mem_setOf_eq]
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨t,ht,h.1⟩
  · rintro ⟨t,ht,h⟩
    let A := s.filter fun k => u < B k ω
    have hA : A.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩
    let k := A.min' hA
    have hk : k ∈ A := Finset.min'_mem _ _
    obtain ⟨hks,hkω⟩ := Finset.mem_filter.mp hk
    refine ⟨k,hks,hkω,?_⟩
    intro j hjs hj
    by_contra! hg
    exact (not_lt.mpr (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hjs,hg⟩))) hj

private theorem first_null {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (s : Finset ℝ≥0) (u : ℝ) (t : ℝ≥0) : NullMeasurableSet (firstAt B s u t) μ := by
  let J := s.filter (fun j => j<t)
  have he : firstAt B s u t = (B t ⁻¹' Ioi u) ∩ ⋂ j ∈ J, B j ⁻¹' Iic u := by
    ext ω
    simp only [firstAt,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Ioi,mem_Iic,mem_iInter,J,
      Finset.mem_filter,and_imp]
  rw [he]
  exact ((hB.aemeasurable t).nullMeasurableSet_preimage measurableSet_Ioi).inter
    (J.nullMeasurableSet_biInter fun j _ => (hB.aemeasurable j).nullMeasurableSet_preimage measurableSet_Iic)

/-- Independence is applied to an event determined by the whole past
restricted to the finitely many grid observations used in the first crossing. -/
theorem first_increment_independence {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (s : Finset ℝ≥0) (u : ℝ) {t b : ℝ≥0} (ht : t ≤ b) :
    μ.real (firstAt B s u t ∩ {ω | 0 ≤ B b ω - B t ω}) =
      μ.real (firstAt B s u t) * μ.real {ω | 0 ≤ B b ω - B t ω} := by
  let past := fun ω (j : Iic t) => B j.1 ω
  let future := fun ω (d : ℝ≥0) => B (t+d) ω - B t ω
  let test (j : ℝ≥0) : Set (Iic t → ℝ) :=
    if h : j<t then Function.eval (⟨j,h.le⟩ : Iic t) ⁻¹' Iic u else univ
  let D : Set (Iic t → ℝ) := Function.eval (⟨t, Set.mem_Iic.mpr (le_refl t)⟩ : Iic t) ⁻¹' Ioi u ∩ ⋂ j ∈ s, test j
  let F : Set (ℝ≥0 → ℝ) := Function.eval (b-t) ⁻¹' Ici 0
  have hD : MeasurableSet D := ((measurable_pi_apply _ ) measurableSet_Ioi).inter
    (s.measurableSet_biInter fun j _ => by
      dsimp only [test]
      split_ifs
      · exact (measurable_pi_apply _) measurableSet_Iic
      · exact MeasurableSet.univ)
  have hF : MeasurableSet F := (measurable_pi_apply _) measurableSet_Ici
  have hpre : past ⁻¹' D = firstAt B s u t := by
    ext ω
    simp only [D,firstAt,past,mem_preimage,mem_inter_iff,mem_Ioi,mem_iInter,mem_setOf_eq,
      Function.eval]
    constructor
    · rintro ⟨hcross,hpre⟩
      refine ⟨hcross,?_⟩
      intro j hj hjt
      simpa only [test,dif_pos hjt,mem_preimage,mem_Iic,Function.eval] using hpre j hj
    · rintro ⟨hcross,hpre⟩
      refine ⟨hcross,?_⟩
      intro j hj
      by_cases hjt : j<t
      · simpa only [test,dif_pos hjt,mem_preimage,mem_Iic,Function.eval] using hpre j hj hjt
      · simp only [test,dif_neg hjt,mem_univ]
  have hfut : future ⁻¹' F = {ω | 0≤B b ω - B t ω} := by
    ext ω
    simp only [future,F,mem_preimage,Function.eval,mem_Ici,mem_setOf_eq,
      show t+(b-t)=b by rw [add_comm,tsub_add_cancel_of_le ht]]
  have hind : IndepFun past future μ := (hB.indepFun_shift t).symm
  have h := congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul D F hD hF)
  simpa only [measureReal_def,hpre,hfut,ENNReal.toReal_mul] using h

/-- One-sided finite-grid maximum bound, allowing the terminal time itself. -/
theorem brownian_grid_crossing_le {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (s : Finset ℝ≥0) (b : ℝ≥0) (hs : ∀ t ∈ s, t≤b) (u : ℝ) :
    μ.real (⋃ t ∈ s, {ω | u < B t ω}) ≤ 2*μ.real {ω | u < B b ω} := by
  let A := firstAt B s u
  let F (t : ℝ≥0) := {ω | 0≤B b ω-B t ω}
  have hd := firstAt_pairwise B s u
  have hAd : PairwiseDisjoint (s : Set ℝ≥0) (fun t => A t ∩ F t) := by
    intro i hi j hj hij
    exact (hd hi hj hij).mono inter_subset_left inter_subset_left
  have hFn (t : ℝ≥0) : NullMeasurableSet (F t) μ :=
    ((hB.aemeasurable b).sub (hB.aemeasurable t)).nullMeasurableSet_preimage measurableSet_Ici
  have hhalf (t : ℝ≥0) : 1/2 ≤ μ.real (F t) := by
    have hh := hB.hasLaw_sub b t
    change 1/2 ≤ μ.real ((B b-B t) ⁻¹' Ici 0)
    rw [← map_measureReal_apply_of_aemeasurable hh.aemeasurable measurableSet_Ici,hh.map_eq]
    exact gaussian_nonnegative_half _
  have hfull : μ.real (⋃ t ∈ s, A t) = ∑ t ∈ s, μ.real (A t) :=
    measureReal_biUnion_finset₀ hd.aedisjoint (fun t _ => first_null hB s u t)
  have hgood : μ.real (⋃ t ∈ s, A t ∩ F t) = ∑ t ∈ s, μ.real (A t ∩ F t) :=
    measureReal_biUnion_finset₀ hAd.aedisjoint (fun t _ => (first_null hB s u t).inter (hFn t))
  have hsub : (⋃ t ∈ s, A t ∩ F t) ⊆ {ω | u < B b ω} := by
    intro ω h
    simp only [mem_iUnion,mem_inter_iff] at h
    obtain ⟨t,_,hA,hF⟩ := h
    have h₁ : u < B t ω := hA.1
    have h₂ : 0 ≤ B b ω-B t ω := hF
    change u < B b ω
    linarith
  have hcount : μ.real (⋃ t ∈ s, A t) * (1/2) ≤ μ.real {ω | u < B b ω} := calc
    _ = ∑ t ∈ s, μ.real (A t)*(1/2) := by rw [hfull,Finset.sum_mul]
    _ ≤ ∑ t ∈ s, μ.real (A t ∩ F t) := Finset.sum_le_sum fun t ht => by
      change μ.real (firstAt B s u t)*(1/2) ≤
        μ.real (firstAt B s u t ∩ {ω | 0≤B b ω-B t ω})
      rw [first_increment_independence hB s u (hs t ht)]
      exact mul_le_mul_of_nonneg_left (hhalf t) measureReal_nonneg
    _ = μ.real (⋃ t ∈ s, A t ∩ F t) := hgood.symm
    _ ≤ _ := measureReal_mono hsub
  rw [← union_firstAt B s u]
  change μ.real (⋃ t ∈ s, A t) ≤ _
  linarith only [hcount]

end RiemannResearch.Analysis.BrownianFiniteCrossing
