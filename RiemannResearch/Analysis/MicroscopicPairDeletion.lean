import RiemannResearch.Analysis.MicroscopicRankDilation
import RiemannResearch.Analysis.MicroscopicRankDeletion
import RiemannResearch.Analysis.MicroscopicRankCover
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.ZeroDPPCollisionLoss
import Mathlib.Tactic

/-!
# Deleting sparse sets of chronological labels in a microscopic box

Source: user-provided rank truncation argument. Only the label diagonal
is excluded. The omitted closed box is dominated by the discarded dilation
weight. The estimates hold uniformly over all choices of deleted labels.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open MicroscopicRankCover MicroscopicRankDeletion ZeroDPPCollisionLoss

theorem pairWeight_ge_half {h x y : ℝ} (hd : |x - y| ≤ h) :
    h / 2 ≤ pairWeight h x y := by
  have h₀ := abs_nonneg (x - y)
  rw [pairWeight, max_eq_left (by linarith), max_eq_left (by linarith)]
  linarith

/-- Reverse to the upper estimate in `observed_sub_rank_bounds`, at width Q
instead of 2Q. Each omitted chronological pair has two orientations, each
worth at least half the physical width. This includes coincident labels. -/
theorem rankTail_le_dilation {T Q : ℝ} (ht : 1 < T) (hq : 0 < Q) (J : ℕ) :
    Q * actualRankTail T Q J ≤ observedDilation T Q - rankDilation T Q J := by
  let x := cutoffOrdinate T
  let S := Finset.range (Ncount 0 T)
  let h := Q / unfoldingScale T
  let a (i j : ℕ) := if i + J < j ∧ x j - x i ≤ h then (1 : ℝ) else 0
  let e (i j : ℕ) := pairWeight h (x i) (x j) -
    (if j ≤ i + J ∧ i ≤ j + J then pairWeight h (x i) (x j) else 0)
  have hl := scale_pos ht
  have hh : 0 < h := div_pos hq hl
  have ht₀ := zero_lt_one.trans ht
  have hm : Monotone x := cutoffOrdinate_monotone T
  have hp (i j : ℕ) : h / 2 * (a i j + a j i) ≤ e i j := by
    dsimp only [a,e]
    by_cases hij : i + J < j ∧ x j - x i ≤ h
    · rw [if_pos hij,if_neg (show ¬(j + J < i ∧ x i - x j ≤ h) by omega),
        if_neg (show ¬(j ≤ i + J ∧ i ≤ j + J) by omega),add_zero,mul_one,sub_zero]
      exact pairWeight_ge_half (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hm (by omega : i ≤ j)))]; exact hij.2)
    rw [if_neg hij]
    by_cases hji : j + J < i ∧ x i - x j ≤ h
    · rw [if_pos hji,if_neg (show ¬(j ≤ i + J ∧ i ≤ j + J) by omega),zero_add,mul_one,sub_zero]
      exact pairWeight_ge_half (by rw [abs_of_nonneg (sub_nonneg.mpr
        (hm (by omega : j ≤ i)))]; exact hji.2)
    rw [if_neg hji,add_zero,mul_zero]
    split
    · exact sub_nonneg.mpr le_rfl
    · rw [sub_zero]; exact (pairWeight_bounds hh.le _ _).1
  rw [observed_sorted,rankDilation,sub_sub_sub_cancel_right,← sub_div]
  simp only [← Finset.sum_sub_distrib]
  change Q * ((∑ i ∈ S, ∑ j ∈ S, a i j) / normalizer T) ≤
    (∑ i ∈ S, ∑ j ∈ S, e i j) / T
  refine le_trans ?_ (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => hp i j) ht₀.le)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [show (∑ i ∈ S, ∑ j ∈ S, a j i) = (∑ i ∈ S, ∑ j ∈ S, a i j) from Finset.sum_comm]
  apply le_of_eq
  rw [show normalizer T = T * unfoldingScale T from mul_div_assoc _ _ _]
  dsimp only [h]
  field_simp
  ring

/-- Both orientations of each distinct-label pair touching B. -/
def deletedPairMass (T Q : ℝ) (B : Finset ℕ) : ℝ :=
  2 * (deletedPairCount (Ncount 0 T) B (cutoffOrdinate T) (Q / unfoldingScale T) /
    (T * unfoldingScale T))

/-- At most 4J ordered near pairs per deleted label. The terms outside
the band are bounded using precisely the discarded dilation weight. -/
theorem deletedPairMass_le_dilation {T Q : ℝ} (ht : 1 < T) (hq : 0 < Q)
    (B : Finset ℕ) (hb : B ⊆ Finset.range (Ncount 0 T)) (J : ℕ) :
    deletedPairMass T Q B ≤ 4 * (J : ℝ) * ((B.card : ℝ) / (T * unfoldingScale T)) +
      2 / Q * (observedDilation T Q - rankDilation T Q J) := by
  have h := normalized_deletedPairCount_le ht Q J B hb
  rw [show normalizer T = T * unfoldingScale T from mul_div_assoc _ _ _] at h
  have hf := (le_div_iff₀ hq).mpr (show actualRankTail T Q J * Q ≤
    observedDilation T Q - rankDilation T Q J by
      rw [mul_comm]; exact rankTail_le_dilation ht hq J)
  rw [deletedPairMass,div_mul_eq_mul_div, mul_div_assoc]
  change deletedPairCount _ _ _ (Q / unfoldingScale T) / _ ≤ _ at h
  linarith only [h,hf]

/-- All rank cutoffs and all deletions have a common height threshold. -/
theorem deletedPairMass_rank_bound {Q : ℝ} (hq : 0 < Q) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ J : ℕ, 0 < J → ∀ B : Finset ℕ,
      B ⊆ Finset.range (Ncount 0 T) →
      deletedPairMass T Q B ≤ 4 * (J : ℝ) * ((B.card : ℝ) / (T * unfoldingScale T)) +
        C / (J : ℝ)^p := by
  obtain ⟨C,hC,h⟩ := dilation_rank_tail hq p
  refine ⟨2 * C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with T h ht
  intro J hj B hb
  refine (deletedPairMass_le_dilation ht hq B hb J).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (h Q hq.le le_rfl J hj).2
    (by positivity : 0 ≤ 2 / Q)).trans_eq ?_
  have hj' : 0 < (J : ℝ) := by exact_mod_cast hj
  field_simp

/-- Uniform absolute continuity of the two-point statistic in the labels.
Fix J for the requested accuracy, then take T large with this J fixed. -/
theorem sparse_deletedPairMass {Q : ℝ} (hq : 0 < Q) {d : ℝ → ℕ}
    (hd : Tendsto (fun T => (d T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ B : Finset ℕ, B ⊆ Finset.range (Ncount 0 T) →
      B.card ≤ d T → deletedPairMass T Q B < ε := by
  obtain ⟨C,hC,h⟩ := deletedPairMass_rank_bound hq 1
  obtain ⟨J,hJ⟩ := exists_nat_gt (C / (ε / 2))
  have hj₀ : 0 < (J : ℝ) := lt_of_le_of_lt (by positivity) hJ
  have hj : 0 < J := by exact_mod_cast hj₀
  have he : C / (J : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hj₀]
    linarith only [(div_lt_iff₀ (half_pos hε)).mp hJ]
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T))
      atTop (𝓝 1) := by
    simpa only [unfoldingScale,mul_div_assoc] using tendsto_count_div_mainTerm
  have hm := (hd.mul hn).const_mul (4 * (J : ℝ))
  rw [zero_mul,mul_zero] at hm
  filter_upwards [h,hm.eventually_lt_const (half_pos hε),hn.eventually_const_lt zero_lt_one,
    eventually_gt_atTop (1 : ℝ)] with T h hu hpos ht
  intro B hs hb
  have hden := mul_pos (zero_lt_one.trans ht) (scale_pos ht)
  have hn₀ := (div_pos_iff_of_pos_right hden).mp hpos
  change 4 * (J : ℝ) * (((d T : ℝ) / (Ncount 0 T : ℝ)) *
    ((Ncount 0 T : ℝ) / (T * unfoldingScale T))) < ε / 2 at hu
  rw [← mul_div_assoc,div_mul_cancel₀ _ hn₀.ne'] at hu
  have hB := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hb) hden.le) (by positivity : 0 ≤ 4 * (J : ℝ))).trans_lt hu
  have ht' := h J hj B hs
  rw [pow_one] at ht'
  linarith only [ht',hB,he]

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
