import RiemannResearch.Analysis.FZSeparatedLabels
import RiemannResearch.Analysis.AriasRodgersDyadicFirstGap
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.DyadicHMHContour
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import Mathlib.Tactic

/-!
# The original comparison and the sine-Palm consecutive gap law

Every internal short gap must touch one deleted label. Keep an extra
term for the last starting label, whose successor can exceed 2T.
The contradiction uses the full consecutive spacing law. It makes
no inference from the two-point correlation function alone.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

open ThreePrimeFirstGap AriasRodgersSpacing AriasRodgersHeight
open MontgomeryPositiveGap SinePalmGapBlockSieve ActualZeroDiscrepancy

theorem dyadic_short_bound {T b s : ℝ} (ht : 2 ≤ T)
    (hs : s ≤ b / (4 * Real.pi)) (B : Finset ℕ)
    (hsep : ∀ i j : ℕ, i < Ncount 0 (2 * T) → j < Ncount 0 (2 * T) →
      i ∉ B → j ∉ B → j ≠ i → b / Real.log (2 * T) < |ordinate j - ordinate i|) :
    dyadicConsecutiveGapCDF T s ≤ (2 * (B.card:ℝ) + 1) / (Ncount T (2 * T) : ℝ) := by
  let J := (dyadicGapStarts T).filter (fun j =>
    unfoldingScale T * (ordinate (j + 1) - ordinate j) ≤ s)
  have ht' : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht'
  have hl := Real.log_pos ht'
  have hl' := Real.log_pos (show 1 < 2 * T by linarith)
  have hlog : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) ht0.ne']
    linarith [Real.log_le_log (by norm_num) ht]
  have hsub : J ⊆ (B ∪ B.image Nat.pred) ∪ {Ncount 0 (2 * T) - 1} := by
    intro j hj
    obtain ⟨h0, hg⟩ := Finset.mem_filter.mp hj
    have hj' := (Finset.mem_Ico.mp h0).2
    by_cases hn : j + 1 < Ncount 0 (2 * T)
    · apply Finset.mem_union_left
      by_cases hi : j ∈ B
      · exact Finset.mem_union_left _ hi
      by_cases hi' : j + 1 ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j + 1, hi', rfl⟩)
      have hmono : ordinate j ≤ ordinate (j + 1) := (ordinate_le_iff_count j _).mpr
        (Nat.le_succ j |>.trans_lt ((ordinate_le_iff_count (j + 1) _).mp le_rfl))
      have hd := hsep j (j + 1) hj' hn hi hi' (by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), div_lt_iff₀ hl'] at hd
      have hu := hg.trans hs
      change Real.log T / (2 * Real.pi) * (ordinate (j + 1) - ordinate j) ≤ b / (4 * Real.pi) at hu
      field_simp at hu
      exfalso
      nlinarith [mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hmono)]
    exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by omega))
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hi := Finset.card_image_le (s := B) (f := Nat.pred)
  have hu := Finset.card_union_le B (B.image Nat.pred)
  rw [Finset.card_singleton] at hh
  have hc : J.card ≤ 2 * B.card + 1 := by omega
  rw [dyadicConsecutiveGapCDF_eq_card]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem small_gap_cdf_zero (hp : SeparatedBulk) :
    ∃ u : ℝ, 0 < u ∧ ∀ s : ℝ, s ≤ u →
      Tendsto (fun T => dyadicConsecutiveGapCDF T s) atTop (𝓝 0) := by
  obtain ⟨b, hb, E, he, h⟩ := hp
  refine ⟨b / (4 * Real.pi), by positivity, ?_⟩
  intro s hs
  have h2 : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hm := (he.comp h2).mul DyadicHMHContour.total_count_div_dyadic_count
  have hlim : Tendsto (fun T : ℝ =>
      (2 * ((E (2 * T)).card:ℝ) + 1) / (Ncount T (2 * T):ℝ)) atTop (𝓝 0) := by
    have hv := (hm.const_mul 2).add dyadic_count_inv_tendsto_zero
    simp only [zero_mul, mul_zero, zero_add] at hv
    refine hv.congr' ?_
    filter_upwards [h2.eventually eventually_count_pos] with T hn
    have hn' : (Ncount 0 (2 * T):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    change 2 * ((((E (2 * T)).card:ℝ) / (Ncount 0 (2 * T):ℝ)) *
      ((Ncount 0 (2 * T):ℝ) / (Ncount T (2 * T):ℝ))) + _ = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn', add_div, one_div, mul_div_assoc]
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun T => by rw [dyadicConsecutiveGapCDF_eq_card]; positivity
  filter_upwards [h2.eventually h, eventually_ge_atTop (2:ℝ)] with T hT ht
  obtain ⟨B, hB, hsep⟩ := separated_labels (by linarith : 1 < 2 * T) hb (E (2 * T))
    (fun i hi => (hT i hi).2.2)
  simpa only [hB] using dyadic_short_bound ht hs B hsep

theorem not_separatedBulk_of_gue {P : ProbabilityMeasure (ℕ → ℝ)}
    (hg : GUESpacings P) : ¬ SeparatedBulk := by
  intro hp
  obtain ⟨u, hu, h⟩ := small_gap_cdf_zero hp
  have hpos := palmFirstGapCDF_div_cube_tendsto.eventually
    (lt_mem_nhds (by positivity : 0 < Real.pi^2 / 9))
  have hl : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hh : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s < u := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)
  obtain ⟨s, hs, hs', hhi⟩ := (hpos.and (hl.and hh)).exists
  have hv := tendsto_nhds_unique (dyadic_consecutiveGapCDF_tendsto_of_gue hg hs'.le)
    (h s (le_of_lt hhi))
  change 0 < palmFirstGapCDF s / s^3 at hs
  rw [hv, zero_div] at hs
  exact lt_irrefl _ hs

theorem not_shiftedComparison_of_gue {P : ProbabilityMeasure (ℕ → ℝ)}
    (hg : GUESpacings P) {α c κ K : ℝ} (hα : 0 < α)
    (hc : 0 < c) (hc' : c < 1) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ) :
    ¬ ShiftedComparison α c κ K :=
  not_shiftedComparison_of_not_separated (not_separatedBulk_of_gue hg) hα hc hc' hk hK hκ

theorem not_shiftedComparison_of_conditionIV {P : ProbabilityMeasure (ℕ → ℝ)}
    (hlaw : SinePalmForwardLaw P) (h : ConditionIV P)
    {α c κ K : ℝ} (hα : 0 < α)
    (hc : 0 < c) (hc' : c < 1) (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ) :
    ¬ ShiftedComparison α c κ K :=
  not_shiftedComparison_of_gue ((gueSpacings_iff_conditionIV hlaw).mpr h) hα hc hc' hk hK hκ

#print axioms not_shiftedComparison_of_gue
#print axioms not_shiftedComparison_of_conditionIV

end RiemannResearch.Analysis.FZInterval
