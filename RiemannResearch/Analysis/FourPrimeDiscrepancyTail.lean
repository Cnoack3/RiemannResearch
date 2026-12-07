/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FordZaharescuFourCellTail
import RiemannResearch.Analysis.SparsePrimeColumnWeakComparison

/-! # A quantitative probability bound for the four-prime perturbation

One height threshold and one probability constant work for every mark cutoff
in both sampling experiments. The field threshold retains the factor four,
the edge power and the exact prime-rounding correction.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology BigOperators Classical
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate DyadicZeroWasserstein

def columnThreshold (T u : ℝ) : ℝ :=
  4*(rows T:ℝ)^(-(4/3):ℝ)*Real.exp (spikeGain T*u)

theorem eventually_column_threshold_implication (K : Set (ℝ × ℝ)) [CompactSpace K] (o : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ (u : ℝ) (ρ : ℂ),
      columnThreshold T u < dist (modifiedThree K o T ρ) (three K o T ρ) →
        u < Real.log T * |ρ.re-1/2| := by
  filter_upwards [eventually_three_column_envelope K o,spikeGain_eventually_nonneg,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with T h hg hL u ρ hbad
  by_contra! hmark
  have he : (4*spikeScale T+spikeRoundoff T)*|ρ.re-1/2| = spikeGain T*(Real.log T*|ρ.re-1/2|) := by
    unfold spikeGain
    field_simp [hL.ne'] <;> ring
  have hρ := h ρ
  rw [he] at hρ
  exact (not_lt.mpr (hρ.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmark hg))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))))) hbad

/-- The field tolerance can shrink with T, and can be chosen from any
mark cutoff u after the sufficiently large height has been fixed. -/
theorem four_prime_joint_discrepancy_tail (K : Set (ℝ × ℝ)) [CompactSpace K]
    (o : RowOrder) (hf : FordZaharescuLemmaTwo) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ U : ℝ in atTop, ∀ u : ℝ, 0≤u →
      (sampleLaw (2*U) (fun ρ => dist (modifiedThree K o (2*U) ρ) (three K o (2*U) ρ)) : Measure ℝ).real
        (Ioi (columnThreshold (2*U) u)) ≤ C*Real.exp (-u/4) ∧
      (windowLaw U (fun ρ => dist (modifiedThree K o (2*U) ρ) (three K o (2*U) ρ)) : Measure ℝ).real
        (Ioi (columnThreshold (2*U) u)) ≤ C*Real.exp (-u/4) := by
  obtain ⟨C,hC,hp⟩ := hf.occurrence_tails
  have h2 : Tendsto (fun U : ℝ => 2*U) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,h2.eventually (eventually_column_threshold_implication K o),h2.eventually eventually_count_pos,
    eventually_window_populated] with U ht hcol hc hd u hu
  let e := fun ρ => dist (modifiedThree K o (2*U) ρ) (three K o (2*U) ρ)
  have hdom (ρ : ℂ) :
      (Ioi (columnThreshold (2*U) u)).indicator (fun _ : ℝ => (1:ℝ)) (e ρ) ≤
        (markEvent (2*U) u).indicator (fun _ : ℂ => (1:ℝ)) (id ρ) := by
    simp only [Set.indicator,mem_Ioi,markEvent,Set.mem_setOf_eq,id_eq,Pi.zero_apply]
    by_cases he : columnThreshold (2*U) u < e ρ
    · simp only [if_pos he,if_pos (hcol u ρ he),le_refl]
    · rw [if_neg he]
      split_ifs <;> norm_num
  constructor
  · apply le_trans _ (ht u hu).1
    rw [sampleLaw_event (2*U) hc _ _ measurableSet_Ioi,
      sampleLaw_event (2*U) hc id _ (measurableSet_markEvent (2*U) u)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro c _
    exact hdom c.1.1
  · apply le_trans _ (ht u hu).2
    rw [windowLaw_event U hd _ _ measurableSet_Ioi,windowLaw_event U hd id _ (measurableSet_markEvent (2*U) u)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro c _
    exact hdom c.1.val

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
