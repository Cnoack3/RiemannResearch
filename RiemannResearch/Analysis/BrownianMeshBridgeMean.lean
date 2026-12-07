/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BrownianPassageBridgeTail
import RiemannResearch.Analysis.PassageMeshTailMean
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # A common measurable error over the Brownian mesh bridges

The continuous bridge maximum is computed on a countable dense clock.
No independence between the cells is needed. A finite union bound followed
by tail integration gives a logarithmic expected maximum for the
standardized bridges.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology NNReal Classical
namespace RiemannResearch.Analysis.BrownianFiniteCrossing
open PrimePhasePassage.Cells (blend)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def elapsed (u : unitInterval) : ℝ≥0 := ⟨(u:ℝ),u.2.1⟩
private theorem continuous_elapsed : Continuous elapsed := continuous_subtype_val.subtype_mk _

def bridgeValue {k : ℕ} (X : Fin k → ℝ≥0 → Ω → ℝ) (r : Fin k) (ω : Ω) (u : unitInterval) : ℝ :=
  |blend (u:ℝ) (X r 0 ω) (X r 1 ω) - X r (elapsed u) ω|

def bridgeMaximum {k : ℕ} (X : Fin k → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨆ a : Fin k × ℕ, bridgeValue X a.1 ω (denseSeq unitInterval a.2)

private theorem continuous_bridgeValue {k : ℕ} {X : Fin k → ℝ≥0 → Ω → ℝ} {ω : Ω} {r : Fin k}
    (hc : Continuous (fun t => X r t ω)) : Continuous (bridgeValue X r ω) := by
  unfold bridgeValue blend
  exact ((((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)).sub (hc.comp continuous_elapsed)).abs

theorem bridgeMaximum_measurable {k : ℕ} {X : Fin k → ℝ≥0 → Ω → ℝ}
    (hX : ∀ r, IsBrownianReal (X r) μ) : AEMeasurable (bridgeMaximum X) μ := by
  apply AEMeasurable.iSup
  intro a
  let u := denseSeq unitInterval a.2
  have h := (hX a.1).toIsPreBrownianReal
  exact (((aemeasurable_const.mul (h.aemeasurable 0)).add
    (aemeasurable_const.mul (h.aemeasurable 1))).sub (h.aemeasurable (elapsed u))).abs

/-- The same measurable error controls every real time in every cell almost surely. -/
theorem bridgeMaximum_dominates {k : ℕ} {X : Fin k → ℝ≥0 → Ω → ℝ}
    (hX : ∀ r, IsBrownianReal (X r) μ) :
    ∀ᵐ ω ∂μ, ∀ (r : Fin k) (u : unitInterval), bridgeValue X r ω u ≤ bridgeMaximum X ω := by
  have hcont : ∀ᵐ ω ∂μ, ∀ r : Fin k, Continuous (fun t => X r t ω) :=
    ae_all_iff.mpr fun r => (hX r).cont
  filter_upwards [hcont] with ω hc
  have hC (r : Fin k) : ∃ M : ℝ, ∀ u, bridgeValue X r ω u ≤ M := by
    obtain ⟨M,hM⟩ := (isCompact_range (continuous_bridgeValue (hc r))).bddAbove
    exact ⟨M,fun u => hM (mem_range_self u)⟩
  choose M hM using hC
  have hb : BddAbove (range (fun a : Fin k × ℕ => bridgeValue X a.1 ω (denseSeq unitInterval a.2))) := by
    refine ⟨∑ r : Fin k, |M r|,?_⟩
    rintro _ ⟨a,rfl⟩
    exact (hM _ _).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun r _ => abs_nonneg (M r)) (Finset.mem_univ a.1)))
  intro r u
  have hclosed : IsClosed {v : unitInterval | bridgeValue X r ω v ≤ bridgeMaximum X ω} :=
    isClosed_le (continuous_bridgeValue (hc r)) continuous_const
  have hs : range (denseSeq unitInterval) ⊆ {v | bridgeValue X r ω v ≤ bridgeMaximum X ω} := by
    rintro _ ⟨j,rfl⟩
    exact le_ciSup hb (r,j)
  exact (hclosed.closure_subset_iff.mpr hs) ((denseRange_denseSeq unitInterval) u)

theorem bridgeMaximum_tail {k : ℕ} (hk : 0<k) {X : Fin k → ℝ≥0 → Ω → ℝ}
    (hX : ∀ r, IsBrownianReal (X r) μ) (s : ℝ) :
    μ.real {ω | s < bridgeMaximum X ω} ≤ (k:ℝ) * (4*Real.exp (1/2-s/2)) := by
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hsub : {ω | s<bridgeMaximum X ω} ⊆ ⋃ r : Fin k, bridgeEvent (X r) s := by
    intro ω hω
    by_contra hno
    change s < ⨆ a : Fin k × ℕ, bridgeValue X a.1 ω (denseSeq unitInterval a.2) at hω
    apply hω.not_ge
    apply ciSup_le
    intro a
    apply le_of_not_gt
    intro ht
    let u := denseSeq unitInterval a.2
    exact hno (mem_iUnion.mpr ⟨a.1,elapsed u,show elapsed u ≤ 1 from u.2.2,ht⟩)
  calc
    _ ≤ μ.real (⋃ r : Fin k, bridgeEvent (X r) s) := measureReal_mono hsub
    _ ≤ ∑ r : Fin k, μ.real (bridgeEvent (X r) s) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin k, 4*Real.exp (1/2-s/2) := Finset.sum_le_sum fun r _ => brownian_bridge_tail (hX r) s
    _ = _ := by simp

theorem bridgeMaximum_mean {k : ℕ} (hk : 0<k) {X : Fin k → ℝ≥0 → Ω → ℝ}
    (hX : ∀ r, IsBrownianReal (X r) μ) :
    Integrable (bridgeMaximum X) μ ∧ (∫ ω, bridgeMaximum X ω ∂μ) ≤ 3+2*Real.log (4*(k:ℝ)) := by
  let a := 1 + 2*Real.log (4*(k:ℝ))
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have ha : 0 ≤ᵐ[μ] bridgeMaximum X := (bridgeMaximum_dominates hX).mono fun ω h =>
    (abs_nonneg _).trans (h ⟨0,hk⟩ 0)
  have ht (t : ℝ) (ht : 0<t) :
      μ.real {ω | a+t<bridgeMaximum X ω} ≤ 1*Real.exp (-(1/2)*t) := by
    apply (bridgeMaximum_tail hk hX _).trans_eq
    have he : 1/2-(a+t)/2 = -Real.log (4*(k:ℝ)) + (-(1/2)*t) := by dsimp [a]; ring
    rw [he,Real.exp_add,Real.exp_neg,Real.exp_log (by positivity : 0 < 4*(k:ℝ))]
    field_simp [hk0.ne'] <;> ring
  obtain ⟨hi,he⟩ := PassageMeshTailMean.mean_of_exponential_tail μ (bridgeMaximum_measurable hX)
    ha (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ)<1/2) ht
  exact ⟨hi,he.trans_eq (by dsimp [a]; ring)⟩

end RiemannResearch.Analysis.BrownianFiniteCrossing
