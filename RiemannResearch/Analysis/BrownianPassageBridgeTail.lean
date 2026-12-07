/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BrownianFiniteCrossing
import RiemannResearch.Analysis.PrimePassageMeshInterpolation
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Bases

/-! # Brownian interpolation on the entire unit interval

Continuity reduces a strict crossing to a countable dense clock. The
finite crossing theorem and the Gaussian exponential moment then give an
exponential two-sided bound for the supremum of the linear bridge error.
This bound suffices for the KMT row transfer and requires no formula for
the exact distribution of the maximum of a Brownian bridge.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology NNReal Classical ENNReal
namespace RiemannResearch.Analysis.BrownianFiniteCrossing
open PrimePhasePassage.Cells (blend)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- One-sided maximal estimate on a continuous physical clock. -/
theorem brownian_clock_crossing_le (hB : IsBrownianReal B μ) (b : ℝ≥0) (u : ℝ) :
    μ.real {ω | ∃ t : ℝ≥0, t≤b ∧ u<B t ω} ≤ 2*μ.real {ω | u<B b ω} := by
  let I := Iic b
  letI : Nonempty I := ⟨⟨b, Set.mem_Iic.mpr (le_refl b)⟩⟩
  obtain ⟨d,hd⟩ := exists_dense_seq I
  let S (n : ℕ) := (Finset.range n).image fun k => (d k).1
  let G (n : ℕ) : Set Ω := ⋃ t ∈ S n, {ω | u < B t ω}
  have hmono : Monotone G := by
    intro n m hnm ω hω
    simp only [G,mem_iUnion] at hω ⊢
    obtain ⟨t,ht,hcross⟩ := hω
    exact ⟨t,Finset.image_subset_image (Finset.range_mono hnm) ht,hcross⟩
  have he : {ω | ∃ t : ℝ≥0, t≤b ∧ u<B t ω} =ᵐ[μ] (⋃ n, G n) := by
    filter_upwards [hB.cont] with ω hc
    apply propext
    change (∃ t : ℝ≥0, t ≤ b ∧ u < B t ω) ↔ ω ∈ ⋃ n, G n
    constructor
    · rintro ⟨t,ht,hω⟩
      let D : Set I := {j | u < B j.1 ω}
      have hD : IsOpen D := isOpen_lt continuous_const (hc.comp continuous_subtype_val)
      obtain ⟨k,hk⟩ := hd.exists_mem_open hD ⟨⟨t,ht⟩,hω⟩
      simp only [G,mem_iUnion]
      exact ⟨k+1,(d k).1,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self k),rfl⟩,hk⟩
    · simp only [G,mem_iUnion,mem_setOf_eq]
      rintro ⟨n,t,ht,hcross⟩
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨_,(d k).2,hcross⟩
  let M := 2*μ.real {ω | u<B b ω}
  have hM : 0 ≤ M := mul_nonneg (by norm_num) measureReal_nonneg
  have hb : μ (⋃ n, G n) ≤ ENNReal.ofReal M := by
    rw [hmono.measure_iUnion]
    apply iSup_le
    intro n
    have ht (t : ℝ≥0) (ht : t ∈ S n) : t≤b := by
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ht
      exact (d k).2
    calc
      μ (G n) = ENNReal.ofReal (μ.real (G n)) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (brownian_grid_crossing_le hB.toIsPreBrownianReal
        (S n) b ht u)
  change (μ {ω | ∃ t : ℝ≥0, t≤b ∧ u<B t ω}).toReal ≤ M
  rw [measure_congr he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hM)

/-- Chernoff at parameter one. This fixed parameter is sufficient for a
logarithmic expected maximum over the cells. -/
theorem brownian_unit_upper_tail (hB : IsPreBrownianReal B μ) (u : ℝ) :
    μ.real {ω | u < B 1 ω} ≤ Real.exp (1/2-u) := by
  have h := hB.hasLaw_eval 1
  have him : Integrable (fun x : ℝ => Real.exp (1*x)) (μ.map (B 1)) := by
    rw [h.map_eq]
    exact integrable_exp_mul_gaussianReal 1
  have hi : Integrable (fun ω => Real.exp (1*B 1 ω)) μ :=
    (integrable_map_measure (by fun_prop) h.aemeasurable).mp him
  have hb := measure_ge_le_exp_mul_mgf (μ:=μ) (X:=B 1) u (by norm_num : (0:ℝ) ≤ 1) hi
  rw [mgf_gaussianReal h.map_eq 1,← Real.exp_add] at hb
  have hs : {ω | u < B 1 ω} ⊆ {ω | u ≤ B 1 ω} := by
    intro ω hω
    exact (show u < B 1 ω from hω).le
  exact (measureReal_mono hs).trans (hb.trans_eq (by congr 1 <;> norm_num <;> ring))

def absoluteClockEvent (B : ℝ≥0 → Ω → ℝ) (u : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ u < |B t ω|}

theorem brownian_absolute_clock (hB : IsBrownianReal B μ) (u : ℝ) :
    μ.real (absoluteClockEvent B u) ≤ 4*Real.exp (1/2-u) := by
  let up (X : ℝ≥0 → Ω → ℝ) := {ω | ∃ t : ℝ≥0, t≤1 ∧ u<X t ω}
  have hsub : absoluteClockEvent B u ⊆ up B ∪ up (-B) := by
    rintro ω ⟨t,ht,h⟩
    by_cases hz : 0 ≤ B t ω
    · rw [abs_of_nonneg hz] at h
      exact Or.inl ⟨t,ht,h⟩
    · rw [abs_of_nonpos (le_of_not_ge hz)] at h
      exact Or.inr ⟨t,ht,h⟩
  have h₁ := (brownian_clock_crossing_le hB 1 u).trans
    (mul_le_mul_of_nonneg_left (brownian_unit_upper_tail hB.toIsPreBrownianReal u) (by norm_num))
  have h₂ := (brownian_clock_crossing_le hB.neg 1 u).trans
    (mul_le_mul_of_nonneg_left (brownian_unit_upper_tail hB.neg.toIsPreBrownianReal u) (by norm_num))
  apply (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

def bridgeEvent (B : ℝ≥0 → Ω → ℝ) (u : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ≥0, t≤1 ∧ u < |blend (t:ℝ) (B 0 ω) (B 1 ω)-B t ω|}

/-- A strictly positive crossing of the bridge forces a crossing of half
that threshold by the absolute Brownian path. -/
theorem bridge_subset_absolute (B : ℝ≥0 → Ω → ℝ) (u : ℝ) :
    bridgeEvent B u ⊆ absoluteClockEvent B (u/2) := by
  rintro ω ⟨t,ht,h⟩
  by_contra hn
  have hpath (s : ℝ≥0) (hs : s≤1) : |B s ω| ≤ u/2 := le_of_not_gt fun hx => hn ⟨s,hs,hx⟩
  have htR : (t:ℝ) ≤ 1 := by exact_mod_cast ht
  have hblend : |blend (t:ℝ) (B 0 ω) (B 1 ω)| ≤ u/2 := by
    unfold blend
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr htR),abs_of_nonneg t.coe_nonneg]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hpath 0 zero_le_one) (sub_nonneg.mpr htR))
      (mul_le_mul_of_nonneg_left (hpath 1 le_rfl) t.coe_nonneg)).trans_eq (by ring)
  have htri : |blend (t:ℝ) (B 0 ω) (B 1 ω)-B t ω| ≤
      |blend (t:ℝ) (B 0 ω) (B 1 ω)|+|B t ω| := by
    simpa only [sub_eq_add_neg,abs_neg] using
      abs_add_le (blend (t:ℝ) (B 0 ω) (B 1 ω)) (-(B t ω))
  have hb := htri.trans (add_le_add hblend (hpath t ht))
  linarith only [hb,h]

theorem brownian_bridge_tail (hB : IsBrownianReal B μ) (u : ℝ) :
    μ.real (bridgeEvent B u) ≤ 4*Real.exp (1/2-u/2) :=
  (measureReal_mono (bridge_subset_absolute B u)).trans (brownian_absolute_clock hB (u/2))

/-- Every translated, standardized interval obeys the same estimate. -/
theorem rescaled_brownian_bridge_tail (hB : IsBrownianReal B μ)
    (s : ℝ≥0) {d : ℝ≥0} (hd : d≠0) (u : ℝ) :
    μ.real (bridgeEvent (fun t ω => (Real.sqrt (d:ℝ))⁻¹ * (B (s+d*t) ω - B s ω)) u) ≤
      4*Real.exp (1/2-u/2) :=
  brownian_bridge_tail ((hB.shift s).smul hd) u

end RiemannResearch.Analysis.BrownianFiniteCrossing
