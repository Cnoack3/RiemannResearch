import RiemannResearch.Analysis.MicroscopicPairDeletion
import RiemannResearch.Analysis.DyadicBoxDeletion
import RiemannResearch.Analysis.MicroscopicRankDeletion
import RiemannResearch.Analysis.FZSeparatedLabels
import RiemannResearch.Analysis.FZComparisonSpacing
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicAnchoredPairTransfer
import RiemannResearch.Analysis.MontgomeryLatticeSineComparison
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.FZShiftedTransfer
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Tactic

/-!
# Positive-gap PCC rules out the original positive-tilt shifted comparison

Source: user-provided separation and rank truncation argument. Only the
separation component of the bulk property is used. No simplicity, tie
estimate, spacing law or RH assumption is added to positive-gap PCC.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open ThreePrimeFirstGap (ordinate_eq_cutoff)
open MicroscopicSelbergPrimeTrace

/-- The relabeling in `separated_labels` keeps every retained
occurrence. Restrict its deletion set to the chronological prefix. -/
theorem separated_prefix_eq_deleted {T b : ℝ} (ht : 1 < T) (hb : 0 < b)
    (E : Finset (Copies T))
    (hsep : ∀ i : Copies T, i ∉ E → ∀ j : Copies T, j ∉ E → j ≠ i →
      b / Real.log T < |j.1.1.im - i.1.1.im|) :
    ∃ A : Finset ℕ, A ⊆ Finset.range (Ncount 0 T) ∧ A.card ≤ E.card ∧
      (full T (b / (2 * Real.pi) / unfoldingScale T) - (Ncount 0 T : ℝ)) /
        (T * unfoldingScale T) = deletedPairMass T (b / (2 * Real.pi)) A := by
  let Q := b / (2 * Real.pi)
  have hq : 0 < Q := by unfold Q; positivity
  obtain ⟨B,hB,hs⟩ := separated_labels ht hb E hsep
  let A := B ∩ Finset.range (Ncount 0 T)
  have ha : A ⊆ Finset.range (Ncount 0 T) := Finset.inter_subset_right
  have hc : A.card ≤ E.card :=
    (Finset.card_le_card (show A ⊆ B from Finset.inter_subset_left)).trans_eq hB
  have hl := DyadicAnchoredSinePairs.scale_pos ht
  have hw : 0 ≤ Q / unfoldingScale T := by positivity
  have heq : full T (Q / unfoldingScale T) - (Ncount 0 T : ℝ) =
      2 * MicroscopicRankDeletion.deletedPairCount (Ncount 0 T) A (cutoffOrdinate T)
        (Q / unfoldingScale T) := by
    rw [full_eq_diagonal_add_deleted hw A,add_sub_cancel_left]
    intro i j hi hj hia hja hn
    have hi' : i ∉ B := fun u => hia (Finset.mem_inter.mpr ⟨u,Finset.mem_range.mpr hi⟩)
    have hj' : j ∉ B := fun u => hja (Finset.mem_inter.mpr ⟨u,Finset.mem_range.mpr hj⟩)
    have hv := hs i j hi hj hi' hj' hn
    rw [ordinate_eq_cutoff hj,ordinate_eq_cutoff hi] at hv
    rw [show Q / unfoldingScale T = b / Real.log T by
      dsimp only [Q,unfoldingScale]; field_simp [Real.log_pos ht]]
    exact hv
  refine ⟨A,ha,hc,?_⟩
  rw [heq]
  exact mul_div_assoc _ _ _

/-- A fixed separation outside a sparse set forces the entire local
distinct-label box, including its atom at zero, to vanish. -/
theorem small_prefix_box_zero (hp : SeparatedBulk) :
    ∃ Q : ℝ, 0 < Q ∧ Tendsto (fun T : ℝ =>
      (full T (Q / unfoldingScale T) - (Ncount 0 T : ℝ)) / (T * unfoldingScale T))
      atTop (𝓝 0) := by
  obtain ⟨b,hb,E,he,h⟩ := hp
  let Q := b / (2 * Real.pi)
  have hq : 0 < Q := by unfold Q; positivity
  refine ⟨Q,hq,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [h,sparse_deletedPairMass hq (d:=fun T => (E T).card) he hε,
    eventually_gt_atTop (1 : ℝ)] with T hT hd ht
  obtain ⟨A,ha,hc,heq⟩ := separated_prefix_eq_deleted ht hb (E T) (fun i hi => (hT i hi).2.2)
  have hl := DyadicAnchoredSinePairs.scale_pos ht
  have hw : 0 ≤ Q / unfoldingScale T := by positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg
    (sub_nonneg.mpr (diagonal_le_full T hw)) (mul_pos (zero_lt_one.trans ht) hl).le)]
  exact heq.trans_lt (hd A ha hc)

/-- Uniform vanishing up to a fixed positive width, with exactly the
prefix normalization used in `PositiveGapPCC`. -/
theorem small_positiveGapMass_zero (hp : SeparatedBulk) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      ∀ q : ℝ, q ≤ Q → positiveGapMass T q < ε := by
  obtain ⟨Q,hQ,h⟩ := small_prefix_box_zero hp
  refine ⟨Q,hQ,?_⟩
  intro ε hε
  filter_upwards [h.eventually_lt_const (show 0 < 2 * ε by positivity),
    eventually_gt_atTop (1 : ℝ)] with T hu ht
  intro q hq
  exact (positiveGapMass_mono ht hq).trans_lt
    (by linarith only [(twice_positiveGapMass_le_box ht hQ.le).trans_lt hu])

/-- Both conventions for forward neighbors vanish on a common nonempty
interval. The closed box also records all distinct-label ties. -/
theorem small_dyadic_pairs_zero (hp : SeparatedBulk) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ q : ℝ, 0 ≤ q → q < Q →
      Tendsto (fun T => boxMean T q) atTop (𝓝 0) ∧
      Tendsto (fun T => forwardMean T q) atTop (𝓝 0) ∧
      Tendsto (fun T => forwardCountMean T q) atTop (𝓝 0) := by
  obtain ⟨Q,hQ,h⟩ := small_prefix_box_zero hp
  refine ⟨Q,hQ,?_⟩
  intro q hq hu
  have hb := boxMean_zero_of_prefix h hq hu
  have hf : Tendsto (fun T => forwardMean T q) atTop (𝓝 0) := by
    have hn (T : ℝ) : 0 ≤ forwardMean T q := by
      rw [forwardMean,anchoredTest_eq_uniform_labels]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        by split <;> norm_num) (by positivity)
    refine squeeze_zero (fun T => hn T) (fun T => ?_) hb
    rw [boxMean_eq_ties_add_twice_forward T hq]
    linarith only [hn T,tieMean_nonneg T]
  refine ⟨hb,hf,?_⟩
  have he := hf.add (upper_boundary_tendsto_zero q)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),scale_grow.eventually_ge_atTop q] with T ht hL
  exact (forwardCountMean_eq ht hq ((div_le_one (DyadicAnchoredSinePairs.scale_pos ht)).mpr hL)).symm

/-- Positive limiting forward mass at arbitrarily small fixed widths
suffices. No value at gap zero is prescribed. -/
theorem not_separatedBulk_of_positive_forward
    (h : ∀ Q : ℝ, 0 < Q → ∃ q : ℝ, 0 < q ∧ q < Q ∧
      ∃ m : ℝ, 0 < m ∧ Tendsto (fun T => forwardMean T q) atTop (𝓝 m)) :
    ¬ SeparatedBulk := by
  intro hp
  obtain ⟨Q,hQ,hzero⟩ := small_dyadic_pairs_zero hp
  obtain ⟨q,hq,hu,m,hm,hlim⟩ := h Q hQ
  exact hm.ne' (tendsto_nhds_unique hlim (hzero q hq.le hu).2.1)

theorem not_separatedBulk_of_positiveGapPCC (h : PositiveGapPCC) : ¬ SeparatedBulk := by
  apply not_separatedBulk_of_positive_forward
  intro Q hQ
  exact ⟨Q / 2,half_pos hQ,half_lt_self hQ,sineGapMass (Q / 2),
    MontgomeryLatticeSine.sineGapMass_strictly_pos (half_pos hQ),
    dyadic_forward_limit_of_positiveGapPCC h (half_pos hQ)⟩

/-- Quantitative converse. Under positive-gap PCC, enforcing a prescribed
separation at *any* sufficiently high cutoff costs a positive proportion
of the actual occurrence labels. There is no simplicity requirement. -/
theorem positive_deletion_density_of_positiveGapPCC (hp : PositiveGapPCC)
    {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∀ E : Finset (Copies T),
      (∀ i : Copies T, i ∉ E → ∀ j : Copies T, j ∉ E → j ≠ i →
        b / Real.log T < |j.1.1.im - i.1.1.im|) →
      δ * (Ncount 0 T : ℝ) ≤ E.card := by
  let Q := b / (2 * Real.pi)
  have hq : 0 < Q := by unfold Q; positivity
  let m := sineGapMass Q
  have hm : 0 < m := MontgomeryLatticeSine.sineGapMass_strictly_pos hq
  obtain ⟨C,hC,h⟩ := deletedPairMass_rank_bound hq 1
  obtain ⟨J,hJ⟩ := exists_nat_gt (C / (m / 2))
  have hj₀ : 0 < (J : ℝ) := lt_of_le_of_lt (by positivity) hJ
  have hj : 0 < J := by exact_mod_cast hj₀
  have he : C / (J : ℝ) < m / 2 := by
    rw [div_lt_iff₀ hj₀]
    linarith only [(div_lt_iff₀ (half_pos hm)).mp hJ]
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T))
      atTop (𝓝 1) := by
    simpa only [unfoldingScale,mul_div_assoc] using tendsto_count_div_mainTerm
  refine ⟨m / (16 * J),by positivity,?_⟩
  filter_upwards [h,hp Q Q hq le_rfl _ (half_pos hm),eventually_gt_atTop (1 : ℝ),
    hn.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)] with T hT hg ht hnT
  intro E hs
  have hden := mul_pos (zero_lt_one.trans ht) (DyadicAnchoredSinePairs.scale_pos ht)
  obtain ⟨A,ha,hc,heq⟩ := separated_prefix_eq_deleted ht hb E hs
  have hbox := twice_positiveGapMass_le_box ht hq.le
  change (full T (Q / unfoldingScale T) - (Ncount 0 T : ℝ)) /
      (T * unfoldingScale T) = deletedPairMass T Q A at heq
  rw [heq] at hbox
  have hu := hT J hj A ha
  rw [pow_one] at hu
  have hg' : -(m / 2) ≤ positiveGapMass T Q - m := (abs_le.mp (hg Q ⟨le_rfl,le_rfl⟩)).1
  have hh : m / 2 ≤ 4 * (J : ℝ) * ((A.card : ℝ) / (T * unfoldingScale T)) := by
    linarith only [he,hbox,hu,hg']
  rw [← mul_div_assoc,le_div_iff₀ hden] at hh
  refine le_trans ?_ (Nat.cast_le.mpr hc)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 16 * (J : ℝ))]
  linarith only [hh,mul_le_mul_of_nonneg_left ((div_lt_iff₀ hden).mp hnT).le hm.le]

theorem not_shiftedComparison_of_positiveGapPCC (h : PositiveGapPCC)
    {α c κ K : ℝ} (hα : 0 < α) (hc : 0 < c) (hc' : c < 1)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ) :
    ¬ ShiftedComparison α c κ K :=
  not_shiftedComparison_of_not_separated (not_separatedBulk_of_positiveGapPCC h)
    hα hc hc' hk hK hκ

theorem not_shiftedComparison_of_dyadicGUE2 (h : DyadicGUE2)
    {α c κ K : ℝ} (hα : 0 < α) (hc : 0 < c) (hc' : c < 1)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ) :
    ¬ ShiftedComparison α c κ K :=
  not_shiftedComparison_of_positiveGapPCC (positiveGapPCC_of_dyadicGUE2 h)
    hα hc hc' hk hK hκ

/-- info: 'RiemannResearch.Analysis.FZInterval.positive_deletion_density_of_positiveGapPCC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_deletion_density_of_positiveGapPCC

/-- info: 'RiemannResearch.Analysis.FZInterval.small_positiveGapMass_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_positiveGapMass_zero

/-- info: 'RiemannResearch.Analysis.FZInterval.small_dyadic_pairs_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_dyadic_pairs_zero

/-- info: 'RiemannResearch.Analysis.FZInterval.not_shiftedComparison_of_positiveGapPCC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_shiftedComparison_of_positiveGapPCC

/-- info: 'RiemannResearch.Analysis.FZInterval.not_shiftedComparison_of_dyadicGUE2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_shiftedComparison_of_dyadicGUE2

end RiemannResearch.Analysis.FZInterval
