/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparsePrimeCellDyadic

/-! # Ford–Zaharescu's Selberg estimate on the actual two sampling measures

Lemma 2 of https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7 counts
zeros on the inclusive symmetric interval |Im ρ| ≤ T. Its statement is kept
as an explicit analytic premise. The positive-height estimate, horizontal
reflection, count normalization and transfer to (T/2,T] use the repository
definitions of the occurrence measures.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology Classical
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open PrimePhasePassage.SharedArray PrimePhasePassage.SharedArray.SparseCells

/-- The enlarged lower cutoff is only for enumerating the finite set. The
indicator includes both ordinates -T and T exactly as in the paper. -/
def fordZaharescuRightCount (T σ : ℝ) : ℝ :=
  ∑ ρ ∈ (zerosIn_finite (-T-1) T).toFinset, (zeroMult ρ : ℝ) *
    (if |ρ.im| ≤ T ∧ σ ≤ ρ.re then 1 else 0)

theorem positive_rightCount_le_fordZaharescu {T : ℝ} (hT : 0 ≤ T) (σ : ℝ) :
    rightInclusiveCount T σ ≤ fordZaharescuRightCount T σ := by
  let D := (zerosIn_finite (-T-1) T).toFinset
  have hsub : cutoff T ⊆ D := by
    intro ρ hρ
    obtain ⟨hz,hpos,hhi⟩ := mem_cutoff.mp hρ
    have he : -T-1 < ρ.im := by linarith
    simpa only [D,Set.Finite.mem_toFinset,zerosIn,Set.mem_setOf_eq] using
      show IsNontrivialZero ρ ∧ -T-1 < ρ.im ∧ ρ.im ≤ T from ⟨hz,he,hhi⟩
  let f (ρ : ℂ) : ℝ := (zeroMult ρ : ℝ)*(if |ρ.im|≤T ∧ σ≤ρ.re then 1 else 0)
  change (∑ ρ ∈ cutoff T, (zeroMult ρ : ℝ)*(if σ≤ρ.re then 1 else 0)) ≤ ∑ ρ ∈ D, f ρ
  calc
    _ = ∑ ρ ∈ cutoff T, f ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      obtain ⟨_,h,h'⟩ := mem_cutoff.mp hρ
      simp only [f,abs_of_pos h,h',true_and]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ => by
      dsimp only [f]
      split_ifs <;> positivity

/-- The uniform, inclusive form of the literature input. -/
def FordZaharescuLemmaTwo : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ T : ℝ, H ≤ T → ∀ σ ∈ Icc (1/2:ℝ) 1,
    fordZaharescuRightCount T σ ≤ C*T^(1-(1/4:ℝ)*(σ-1/2))*Real.log T

theorem FordZaharescuLemmaTwo.selberg (hf : FordZaharescuLemmaTwo) :
    UniformSelbergDensity (1/4) := by
  obtain ⟨C,H,hC,hH,h⟩ := hf
  exact ⟨C,H,hC,hH,fun T hT σ hσ =>
    (positive_rightCount_le_fordZaharescu (zero_le_one.trans (hH.le.trans hT)) σ).trans (h T hT σ hσ)⟩

theorem FordZaharescuLemmaTwo.tight (hf : FordZaharescuLemmaTwo) : ScaledHorizontalTight :=
  scaledHorizontalTight_of_density (by norm_num) hf.selberg

def markEvent (T u : ℝ) : Set ℂ := {ρ | u < Real.log T * |ρ.re-1/2|}

theorem measurableSet_markEvent (T u : ℝ) : MeasurableSet (markEvent T u) :=
  (isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_re.sub continuous_const).abs)).measurableSet

theorem cumulative_scaled_mark_event {T : ℝ} (hT : 1<T) (hN : 0<Ncount 0 T) (u : ℝ) :
    (sampleLaw T id : Measure ℂ).real (markEvent T u) = scaledHorizontalTail T u := by
  rw [sampleLaw_event T hN id _ (measurableSet_markEvent T u),scaledHorizontalTail_eq_copies hT]
  simp only [Set.indicator,markEvent,Set.mem_setOf_eq,id_eq,Pi.zero_apply]

theorem dyadic_scaled_mark_event {U : ℝ} (hN : 0<Ncount U (2*U)) (u : ℝ) :
    (windowLaw U id : Measure ℂ).real (markEvent (2*U) u) =
      DyadicZeroWasserstein.massSum U (fun ρ => if u < Real.log (2*U)*|ρ.re-1/2| then 1 else 0) /
        DyadicZeroWasserstein.mass U := by
  rw [windowLaw_event U hN id _ (measurableSet_markEvent (2*U) u)]
  simp only [Set.indicator,markEvent,Set.mem_setOf_eq,id_eq,Pi.zero_apply]

/-- A single constant works for every threshold, for the actual cumulative
and dyadic laws. The logarithmic scale in the moving window is its upper height. -/
theorem FordZaharescuLemmaTwo.occurrence_tails (hf : FordZaharescuLemmaTwo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ U : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
      (sampleLaw (2*U) id : Measure ℂ).real (markEvent (2*U) u) ≤ C*Real.exp (-u/4) ∧
      (windowLaw U id : Measure ℂ).real (markEvent (2*U) u) ≤ C*Real.exp (-u/4) := by
  obtain ⟨A,hA,hcum⟩ := scaledHorizontalTail_exponential hf.selberg
  obtain ⟨B,_,hwin⟩ := dyadic_scaledHorizontalTail_exponential hf.selberg
  have h2 : Tendsto (fun U : ℝ => 2*U) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [h2.eventually hcum,h2.eventually eventually_count_pos,h2.eventually_gt_atTop 1,
    hwin,eventually_window_populated] with U hc hN hU hw hd u hu
  have heq : -((1/4:ℝ)*u) = -u/4 := by ring
  rw [cumulative_scaled_mark_event hU hN,dyadic_scaled_mark_event hd]
  constructor
  · exact (hc u hu).trans (by rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact (hw u hu).trans (by rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end RiemannResearch.Analysis.ActualZeroOrdinate
