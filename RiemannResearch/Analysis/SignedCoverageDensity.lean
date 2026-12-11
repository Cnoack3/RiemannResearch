import RiemannResearch.Analysis.SignedCoverageEdge
import RiemannResearch.Analysis.CoarseDyadicAnchorLoss
import RiemannResearch.Analysis.SignedCoverageRanks
import RiemannResearch.Analysis.SinePalmCoverageLoss

/-!
# Simple critical density from signed coverage

Source: the signed occurrence detector coverage note and the signed coverage
and sine–Palm targets on *To Be Proven*. The outgoing rank contributes zero
to the adjacent tie count. The exact minimum therefore telescopes across
complete height blocks. Only the upper comparison at arbitrarily small fixed
rational strikes is needed for density one.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.SignedCoverageRanks

open ActualZeroOrdinate ActualZeroCollisionCertificate ThreePrimeFirstGap
open AriasRodgersHeight MontgomeryPositiveGap AnchoredPrimeStopLoss
open SignedOccurrenceSlidingDetector SignedCoverageGeometry SinePalmGapBlockSieve

/-- No tie crosses a complete upper cutoff, even when the cutoff is a zero height. -/
theorem adjacentTies_rankList {U : ℝ} {j n : ℕ} (hend : j + n = Ncount 0 U) :
    adjacentTies (rankList j n) = block mark j n := by
  induction n generalizing j with
  | zero => simp [rankList, adjacentTies, block]
  | succ n ih =>
    cases n with
    | zero =>
      have hu : endRank j ≤ j + 1 := by
        have h := endRank_le (H := U) (show j < Ncount 0 U by omega)
        omega
      have hz : mark j = 0 := by rw [mark_eq, if_neg (not_lt_of_ge hu)]
      simp [rankList, adjacentTies, block, hz]
    | succ n =>
      have hm : ordinate j ≤ ordinate (j+1) :=
        (ordinate_le_iff_count _ _).mpr
          ((Nat.lt_succ_self j).trans (lt_endRank (j+1)))
      have he : ordinate j = ordinate (j+1) ↔ j+1 < endRank j := by
        rw [endRank, ← ordinate_le_iff_count]
        exact ⟨fun h => h.ge, fun h => le_antisymm hm h⟩
      have hstep : block mark j (n+1+1) = mark j + block mark (j+1) (n+1) := by
        rw [show n+1+1 = 1+(n+1) by omega, block_add]
        simp [block]
      change (if ordinate j = ordinate (j+1) then 1 else 0) +
        adjacentTies (rankList (j+1) (n+1)) = _
      rw [ih (j := j+1) (by omega), hstep, mark_eq]
      simp only [he]

/-- At every width the lost coverage bounds the adjacent ties. The bound is
attained on an entire interval of positive widths. -/
theorem coverageLoss_bounds_and_attains {A T : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (ht : 0 ≤ T) :
    (∀ h : ℝ, 0 < h →
      (block mark (Ncount 0 T) (Ncount T (2*T)) : ℝ) ≤ coverageLoss A T (2*T) h) ∧
    (∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 < h → h ≤ η →
      coverageLoss A T (2*T) h = (block mark (Ncount 0 T) (Ncount T (2*T)) : ℝ)) := by
  have hs : (dyadicLabels T).Pairwise (· ≤ ·) := sorted_rankList _ _
  have he : adjacentTies (dyadicLabels T) = block mark (Ncount 0 T) (Ncount T (2*T)) :=
    adjacentTies_rankList (Ncount_add (a := 0) (b := T) ht (show T ≤ 2*T by linarith)).symm
  have hcov (h : ℝ) (hh : 0 < h) : coverageLoss A T (2*T) h = gapLoss h (dyadicLabels T) := by
    have hfun : count A T (2*T) h = labelCount h (dyadicLabels T) :=
      funext (count_eq_global_labels hA hb ht h)
    rw [coverageLoss, hfun, integral_labelLoss hh _ hs]
  obtain ⟨η, hη, hmin⟩ := exists_small_gapLoss_eq_adjacentTies _ hs
  refine ⟨fun h hh => ?_, η, hη, fun h hh hle => ?_⟩
  · rw [hcov h hh, ← he]
    exact adjacentTies_le_gapLoss _ _
  · rw [hcov h hh, hmin h hh hle, he]

/-- Eventual small coverage loss at some positive width, allowed to depend
on both the height and the tolerance, suffices for simple critical density. -/
theorem simpleCriticalDensity_of_coverage_budget {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ w : ℝ, 0 < w ∧
      coverageLoss A T (2*T) w / (Ncount T (2*T) : ℝ) ≤ ε) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply coarse_probe_iff_simple.mp
  apply coarse_probe_iff_ties.mpr
  intro ε hε
  have htop : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [htop.eventually (h ε hε)] with k hk
  obtain ⟨w, hw, hbudget⟩ := hk
  have hlo := (coverageLoss_bounds_and_attains hA hb (T := (2:ℝ)^k) (by positivity)).1 w hw
  have hpow : (2:ℝ) * 2^k = 2^(k+1) := by rw [pow_succ, mul_comm]
  rw [hpow] at hbudget hlo
  by_cases hz : size k = 0
  · simp [ties, block, hz]
  have hpos : (0:ℝ) < size k := by exact_mod_cast Nat.pos_of_ne_zero hz
  exact hlo.trans ((div_le_iff₀ hpos).mp hbudget)

/-- The exact positive-width target for the dyadic signed detector is
equivalent to density one of simple critical zeros. No moment hypothesis
is needed for either direction. -/
theorem simpleCriticalDensity_iff_signedCoverage {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    ∃ w : ℝ → ℝ, (∀ᶠ T in atTop, 0 < w T) ∧
      Tendsto (fun T => coverageLoss A T (2*T) (w T) / (Ncount T (2*T) : ℝ))
        atTop (𝓝 0) := by
  constructor
  · intro hs
    have hex (T : ℝ) : ∃ w : ℝ, 0 < w ∧ (0 ≤ T →
        coverageLoss A T (2*T) w = (block mark (Ncount 0 T) (Ncount T (2*T)) : ℝ)) := by
      by_cases ht : 0 ≤ T
      · obtain ⟨η,hη,hh⟩ := (coverageLoss_bounds_and_attains hA hb ht).2
        exact ⟨η, hη, fun _ => hh η hη le_rfl⟩
      · exact ⟨1, zero_lt_one, fun h => (ht h).elim⟩
    choose w hw he using hex
    refine ⟨w, Eventually.of_forall hw, ?_⟩
    have htop : Tendsto (fun T : ℝ => 2*T) atTop atTop := tendsto_atTop.mpr
      fun b => (eventually_ge_atTop (b/2)).mono fun _ h => by linarith
    have hu := ((anchoredLoss_zero_iff_simple.mpr hs).comp htop).mul
      DyadicHMHContour.total_count_div_dyadic_count
    rw [zero_mul] at hu
    apply squeeze_zero' _ _ hu
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
      rw [he T ht]
      positivity
    · filter_upwards [eventually_ge_atTop (0:ℝ), htop.eventually eventually_count_pos]
        with T ht hN
      have hn : (Ncount 0 (2*T) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      have hle : block mark (Ncount 0 T) (Ncount T (2*T)) ≤ zeroInteriorGapCount (2*T) := by
        have h := (window_stop_loss ht (show T ≤ 2*T by linarith)).2
        omega
      change _ ≤ anchoredLoss (2*T) * ((Ncount 0 (2*T) : ℝ) / (Ncount T (2*T) : ℝ))
      rw [he T ht, anchoredLoss_eq, ← mul_div_assoc, div_mul_cancel₀ _ hn]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
  · rintro ⟨w, hw, hlim⟩
    apply simpleCriticalDensity_of_coverage_budget hA hb
    intro ε hε
    filter_upwards [hw, hlim.eventually_lt_const hε] with T hp hu
    exact ⟨w T, hp, hu.le⟩

/-- A one-sided comparison on any set of fixed rational strikes accumulating
at zero suffices. The upper bound uses the integrated sine–Palm model. -/
theorem simpleCriticalDensity_of_smallRationalPalmUpper {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅)
    (h : ∀ δ : ℝ, 0 < δ → ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < δ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        coverageLoss A T (2*T) ((q : ℝ) / unfoldingScale T) / (Ncount T (2*T) : ℝ) ≤
          palmCoverageLoss (q : ℝ) + ε) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply simpleCriticalDensity_of_coverage_budget hA hb
  intro ε hε
  have hsmall := palmCoverageLoss_tendsto_zero.eventually_lt_const (half_pos hε)
  unfold Filter.Eventually at hsmall
  obtain ⟨δ, hδ, hmodel⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  obtain ⟨q, hq, hqd, hu⟩ := h δ hδ
  have hm : palmCoverageLoss (q : ℝ) < ε / 2 := hmodel ⟨hq, hqd⟩
  filter_upwards [hu _ (half_pos hε), eventually_gt_atTop (1:ℝ)] with T hbound ht
  exact ⟨(q : ℝ) / unfoldingScale T, div_pos hq (DyadicAnchoredSinePairs.scale_pos ht),
    hbound.trans (by linarith)⟩

open SignedCoverageEdge

/-- The two horizontal sides and the oriented left side suffice for this
criterion. One width schedule may be used on both sides of the comparison. -/
theorem simpleCriticalDensity_iff_threeSideLoss :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
    ∃ w : ℝ → ℝ, (∀ᶠ T in atTop, 0 < w T) ∧
      Tendsto (fun T => normalizedThreeSideLoss T (w T)) atTop (𝓝 0) := by
  have hb := ActualZeroReciprocalConstant.cutoff_one_empty
  rw [simpleCriticalDensity_iff_signedCoverage zero_lt_one hb]
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  have he : Tendsto (fun T => coverageLoss 1 T (2*T) (w T) / (Ncount T (2*T) : ℝ) -
      normalizedThreeSideLoss T (w T)) atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := 4 * Real.pi * rightConstant)).div_atTop
      Real.tendsto_log_atTop
    apply squeeze_zero_norm' _ hlim
    filter_upwards [hw, dyadic_coverage_sub_threeSideLoss_uniform zero_lt_one hb] with T hp h
    rw [Real.norm_eq_abs]
    exact h _ hp
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub he
  · intro h
    simpa only [sub_add_cancel, zero_add] using he.add h

end RiemannResearch.Analysis.SignedCoverageRanks
