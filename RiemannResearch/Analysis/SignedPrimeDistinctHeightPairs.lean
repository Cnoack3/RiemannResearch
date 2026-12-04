/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.InghamMovingBandZeroGaps
import RiemannResearch.Analysis.MicroscopicDistinctGapMomentTransfer
import RiemannResearch.Analysis.MontgomeryPositiveGapDeletion

/-!
# Distinct-height positive pairs on a signed contour inside a moving band

The inverse of the signed Landau prefix decodes occurrence heights. The
horizontal selection is supplied separately. An ordinate survives when any
copy at that height lies in the band. Each surviving ordinate contributes
once, including when inside and outside copies have the same ordinate.

The finite loss of distinct pairs is bounded by the occurrence-pair loss
incident to exterior labels. The comparison with the sine law uses the
short-window second-moment upper bound of Goldston–Lee–Schettler–Suriajaya
(https://doi.org/10.1112/mtk.70127) via the existing distinct-height transfer.
The fixed microscopic signed-pair limit is an arithmetic premise.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate PrimeCountingWindow
open ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs
open MicroscopicPositiveGapProjection DistinctOrdinatePCC

/-- All decoded heights occupied by at least one member of the supplied mask. -/
def primeBandHeights (A T : ℝ) (s : Finset (Copies T)) : Finset ℝ :=
  ((Finset.range ⌊primePrefix A T⌋₊).image (primeLabelHeight A T)).filter
    (· ∈ s.image (copyOrdinate T))

theorem primeBandHeights_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (T : ℝ) (s : Finset (Copies T)) :
    primeBandHeights A T s = s.image (copyOrdinate T) := by
  classical
  ext y
  rw [primeBandHeights, Finset.mem_filter, primePrefix_eq_count hA hb, Nat.floor_natCast]
  constructor
  · exact And.right
  · intro hy
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hy
    have hm := mem_chronologicalList.mpr ⟨c,hc⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    have hj : i.val < Ncount 0 T := by simpa using i.isLt
    refine ⟨Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr hj, ?_⟩, hy⟩
    rw [primeLabelHeight_eq_cutoffOrdinate hA hb hj, cutoffOrdinate_eq_get i.isLt]
    exact hi

private abbrev forwardTest (T q : ℝ) (e : ℝ × ℝ) : Prop :=
  0 < unfoldingScale T * (e.2-e.1) ∧ unfoldingScale T * (e.2-e.1) ≤ q

open scoped Classical in
private def forwardPairs (T q : ℝ) (H : Finset ℝ) : Finset (ℝ × ℝ) :=
  (H ×ˢ H).filter (forwardTest T q)

/-- One positive orientation per eligible unordered pair, divided by the
full physical normalizer D(T). Self-pairs and coincident heights contribute zero. -/
def primeDistinctPairMass (A T q : ℝ) (s : Finset (Copies T)) : ℝ :=
  ((forwardPairs T q (primeBandHeights A T s)).card : ℝ) /
    (T * Real.log T / (2 * Real.pi))

/-- Right-continuous signed ranks at both ends discard the whole fiber at
the anchor and include the whole fiber at the upper endpoint. -/
theorem primeLabel_forward_rank_iff {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (a q : ℝ) {j : ℕ} (hj : j < ⌊primePrefix A T⌋₊) :
    (0 < unfoldingScale T * (primeLabelHeight A T j - a) ∧
      unfoldingScale T * (primeLabelHeight A T j - a) ≤ q) ↔
      ⌊primePrefix A (min T a)⌋₊ ≤ j ∧
      j < ⌊primePrefix A (min T (a + q / unfoldingScale T))⌋₊ := by
  simp only [primePrefix_eq_count hA hb,Nat.floor_natCast] at hj ⊢
  rw [primeLabelHeight_eq_cutoffOrdinate hA hb hj]
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hlo := cutoffOrdinate_le_iff_lt_Ncount (b := a) hj
  have hhi := cutoffOrdinate_le_iff_lt_Ncount (b := a + q / unfoldingScale T) hj
  constructor
  · rintro ⟨hpos, hup⟩
    have hgt : a < cutoffOrdinate T j := by
      have := (mul_pos_iff_of_pos_left hL).mp hpos
      linarith
    have hle : cutoffOrdinate T j - a ≤ q / unfoldingScale T :=
      (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hup)
    exact ⟨le_of_not_gt (fun h => (not_le.mpr hgt) (hlo.mpr h)),hhi.mp (by linarith)⟩
  · rintro ⟨hlo', hhi'⟩
    have hgt : a < cutoffOrdinate T j := lt_of_not_ge (fun h => (not_lt.mpr hlo') (hlo.mp h))
    have hle := hhi.mpr hhi'
    refine ⟨mul_pos hL (sub_pos.mpr hgt), ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (by linarith)

open scoped Classical in
/-- Exact evaluation by signed rank intervals, intersected with the supplied
band and deduplicated at both endpoints. -/
theorem primeDistinctPairMass_eq_rankWindows {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (q : ℝ) (s : Finset (Copies T)) :
    primeDistinctPairMass A T q s =
      (∑ a ∈ primeBandHeights A T s, (((primeBandHeights A T s).filter (fun b =>
        ∃ j < ⌊primePrefix A T⌋₊, primeLabelHeight A T j = b ∧
          ⌊primePrefix A (min T a)⌋₊ ≤ j ∧
          j < ⌊primePrefix A (min T (a + q / unfoldingScale T))⌋₊)).card : ℝ)) /
        (T * Real.log T / (2 * Real.pi)) := by
  classical
  let H := primeBandHeights A T s
  have hr (a b : ℝ) (h : b ∈ H) : forwardTest T q (a,b) ↔
      ∃ j < ⌊primePrefix A T⌋₊, primeLabelHeight A T j = b ∧
        ⌊primePrefix A (min T a)⌋₊ ≤ j ∧
        j < ⌊primePrefix A (min T (a + q / unfoldingScale T))⌋₊ := by
    constructor
    · intro hgap
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      have hbound := Finset.mem_range.mp hj
      exact ⟨j,hbound,he,(primeLabel_forward_rank_iff hA hb hT a q hbound).mp (by simpa only [he,forwardTest] using hgap)⟩
    · rintro ⟨j, hj, he, hl, hu⟩
      exact he ▸ (primeLabel_forward_rank_iff hA hb hT a q hj).mpr ⟨hl,hu⟩
  unfold primeDistinctPairMass
  congr 1
  simp only [forwardPairs,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb' => ?_
  by_cases hf : forwardTest T q (a,b)
  · rw [if_pos hf, if_pos ((hr a b hb').mp hf)]
  · rw [if_neg hf, if_neg (fun h => hf ((hr a b hb').mpr h))]

/-- Counting both orientations without choosing an ordering gives exactly two
copies of the strict positive statistic. The absolute gap excludes zero. -/
theorem primeDistinctPairMass_two_orientations (A T q : ℝ) (s : Finset (Copies T)) :
    (∑ a ∈ primeBandHeights A T s, ∑ b ∈ primeBandHeights A T s,
      if 0 < |unfoldingScale T * (b-a)| ∧ |unfoldingScale T * (b-a)| ≤ q
        then (1 : ℝ) else 0) / (T * Real.log T / (2 * Real.pi)) =
        2 * primeDistinctPairMass A T q s := by
  classical
  let H := primeBandHeights A T s
  let f (a b : ℝ) := if forwardTest T q (a,b) then (1:ℝ) else 0
  have he (a b : ℝ) :
      (if 0 < |unfoldingScale T * (b-a)| ∧ |unfoldingScale T * (b-a)| ≤ q
        then (1:ℝ) else 0) = f a b + f b a := by
    let u := unfoldingScale T * (b-a)
    have hu : unfoldingScale T * (a-b) = -u := by dsimp [u]; ring
    have hforward : unfoldingScale T * (b - a) = u := rfl
    dsimp only [f,forwardTest]
    rw [hu,hforward]
    rcases lt_trichotomy u 0 with h | h | h
    · by_cases hq : -u ≤ q <;> simp [abs_of_neg h, h.not_gt, neg_pos.mpr h,hq]
    · simp [h]
    · by_cases hq : u ≤ q <;> simp [abs_of_pos h,h,not_lt.mpr (neg_nonpos.mpr h.le),hq]
  have hc : ((forwardPairs T q H).card : ℝ) = ∑ a ∈ H, ∑ b ∈ H, f a b := by
    simp only [forwardPairs, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_product, f]
  have hflip : (∑ a ∈ H, ∑ b ∈ H, f b a) = ∑ b ∈ H, ∑ a ∈ H, f b a := Finset.sum_comm
  change _ / _ = 2 * (((forwardPairs T q H).card : ℝ) / _)
  simp only [he, Finset.sum_add_distrib]
  change ((∑ a ∈ H, ∑ b ∈ H, f a b) + (∑ a ∈ H, ∑ b ∈ H, f b a)) / _ = _
  rw [hflip, hc]
  ring

private theorem full_distinct_count (T q : ℝ) :
    distinctPositiveMass T q = ((forwardPairs T q (actualOrdinateSupport T)).card : ℝ) /
      (T * Real.log T / (2 * Real.pi)) := by
  classical
  change (∑ a ∈ actualOrdinateSupport T, ∑ b ∈ actualOrdinateSupport T,
    if a = b then 0 else gapIndicator T q a b) / _ = _
  have h (a b : ℝ) : (if a = b then 0 else gapIndicator T q a b) =
      (if forwardTest T q (a,b) then (1:ℝ) else 0) := by
    by_cases hab : a = b
    · subst b; simp [forwardTest]
    · rw [if_neg hab]
      by_cases htest : 0 < (Real.log T / (2*Real.pi))*(b-a) ∧
        (Real.log T / (2*Real.pi))*(b-a) ≤ q <;>
        simp [gapIndicator,forwardTest,unfoldingScale,htest]
  simp only [h,forwardPairs,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,Finset.sum_product]
  rfl

/-- A lost distinct-height pair has a positive-gap occurrence lift incident
to the exterior. Mixed fibers that still have a retained copy incur no loss. -/
theorem distinctPrimePair_loss_bounds {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (q : ℝ) (s : Finset (Copies T)) :
    0 ≤ distinctPositiveMass T q - primeDistinctPairMass A T q s ∧
    distinctPositiveMass T q - primeDistinctPairMass A T q s ≤
      positiveGapMass T q - retainedPositiveGapMass T q (Finset.univ \ s) := by
  classical
  let U := actualOrdinateSupport T
  let H := s.image (copyOrdinate T)
  let P := forwardPairs T q U
  let R := forwardPairs T q H
  let E := Finset.univ \ s
  let liftHeight (e : Copies T × Copies T) := (copyOrdinate T e.1, copyOrdinate T e.2)
  let I := (incident Finset.univ E).filter (fun e => forwardTest T q (liftHeight e))
  have hu : H ⊆ U := Finset.image_subset_image (Finset.subset_univ _)
  have hr : R ⊆ P := by
    intro e he
    obtain ⟨hp, ht⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hu (Finset.mem_product.mp hp).1,hu (Finset.mem_product.mp hp).2⟩,ht⟩
  have hsub : P \ R ⊆ I.image liftHeight := by
    rintro ⟨a,b⟩ ht
    obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨hm, hab⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb'
    have he : liftHeight (i,j) = (a,b) := Prod.ext hi hj
    apply Finset.mem_image.mpr
    refine ⟨(i,j),Finset.mem_filter.mpr ⟨?_,by rw [he]; exact hab⟩,he⟩
    by_cases hsi : i ∈ s
    · have hsj : j ∉ s := by
        intro hsj
        apply hn
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨i,hsi,hi⟩, Finset.mem_image.mpr ⟨j,hsj,hj⟩⟩,hab⟩
      exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hsj⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hsi⟩,Finset.mem_univ _⟩)
  have hc : (P \ R).card ≤ I.card := (Finset.card_le_card hsub).trans Finset.card_image_le
  have he : (P \ R).card + R.card = P.card := Finset.card_sdiff_add_card_eq_card hr
  have hd : 0 ≤ T * Real.log T / (2 * Real.pi) :=
    div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity)
  have hi : (I.card : ℝ) = ∑ e ∈ incident Finset.univ E, positiveGapIndicator T q e := by
    simp only [I, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hx : forwardTest T q (liftHeight e)
    · have hx' : 0 < unfoldingScale T * (copyOrdinate T e.2 - copyOrdinate T e.1) ∧
          unfoldingScale T * (copyOrdinate T e.2 - copyOrdinate T e.1) ≤ q := hx
      simp [hx,hx',positiveGapIndicator]
    · have hx' : ¬(0 < unfoldingScale T * (copyOrdinate T e.2 - copyOrdinate T e.1) ∧
          unfoldingScale T * (copyOrdinate T e.2 - copyOrdinate T e.1) ≤ q) := hx
      simp [hx,hx',positiveGapIndicator]
  rw [full_distinct_count, primeDistinctPairMass, primeBandHeights_eq hA hb,
    ← sub_div, positiveGapMass_sub_retained_eq]
  change 0 ≤ ((P.card : ℝ) - R.card) / _ ∧
    ((P.card : ℝ) - R.card) / _ ≤ (∑ e ∈ incident Finset.univ E, _) / _
  have hreal : (P.card : ℝ) - R.card = ((P \ R).card : ℝ) := by
    have he' : ((P \ R).card : ℝ) + R.card = P.card := by exact_mod_cast he
    linarith only [he']
  rw [hreal, ← hi]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd, div_le_div_of_nonneg_right (by exact_mod_cast hc) hd⟩

/-- The closed count-density Ingham band retains boundary copies. -/
def inghamPairBand (T margin : ℝ) : Finset (Copies T) :=
  centralStrip T (Real.log T * (inghamDensityBandEdge T margin - 1/2))

private theorem inghamPairBand_exterior (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ => ((Finset.univ \ inghamPairBand T (g T)).card : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hbound := (tendsto_inclusiveFraction_inghamDensityBandEdge g hg).const_mul (2:ℝ)
  simp only [mul_zero] at hbound
  apply squeeze_zero' (Eventually.of_forall fun T =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ hbound
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hg.eventually_ge_atTop 0] with T ht hl hgT
  let r := inghamDensityBandEdge T (g T)-1/2
  have hr : 0 ≤ r := by
    dsimp [r,inghamDensityBandEdge]
    rw [add_sub_cancel_left]
    exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hl))
      (mul_nonneg (by norm_num) hgT)) (Real.log_pos ht).le
  change ((Finset.univ \ centralStrip T (Real.log T * r)).card : ℝ) / _ ≤ _
  rw [horizontal_strip_outside_card ht r, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : 1/2 + r = inghamDensityBandEdge T (g T) := by dsimp [r]; ring
  simpa only [he] using strictTail_le_twice_inclusive T r hr

/-- A single occurrence row moment of order greater than one controls the
distinct-pair deletion error simultaneously for all widths at most Q. -/
theorem inghamDistinctPrimePairs_loss_uniform {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) {p C : ℝ} (hp : 1 < p)
    (hrow : ∀ᶠ T : ℝ in atTop, (∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ *
      rowMass Finset.univ (gapWeight T) i ^ p) ≤ C) (Q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, q ≤ Q →
      |distinctPositiveMass T q - primeDistinctPairMass A T q (inghamPairBand T (g T))| < ε := by
  let E := fun T => Finset.univ \ inghamPairBand T (g T)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_compact_positiveGapMass_delete_small E hp hrow (inghamPairBand_exterior g hg) Q hε]
    with T ht hs
  intro q hq
  have h := distinctPrimePair_loss_bounds hA hb ht q (inghamPairBand T (g T))
  rw [abs_of_nonneg h.1]
  exact (h.2.trans (le_abs_self _)).trans_lt (hs q hq)

/-- At order two the arithmetic input is the positive rational width sine
comparison on the retained distinct signed-contour heights. No HMH premise
is needed. The short-window upper and one row moment are explicit. -/
theorem positiveGapPCC_iff_inghamDistinctPrimePairs {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) (hm : ShortWindowSecondMomentUpper)
    {p C : ℝ} (hp : 1 < p)
    (hrow : ∀ᶠ T : ℝ in atTop, (∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ *
      rowMass Finset.univ (gapWeight T) i ^ p) ≤ C) :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ =>
      primeDistinctPairMass A T q (inghamPairBand T (g T))) atTop (𝓝 (sineGapMass q)) := by
  rw [positiveGapPCC_iff_distinctLaw_of_shortUpper hm]
  have hdiff (q : ℚ) : Tendsto (fun T : ℝ => distinctPositiveMass T q -
      primeDistinctPairMass A T q (inghamPairBand T (g T))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [inghamDistinctPrimePairs_loss_uniform hA hb g hg hp hrow (q:ℝ) hε]
      with T h
    simpa only [Real.dist_eq,sub_zero] using h q le_rfl
  constructor <;> intro h q hq
  · simpa only [sub_sub_cancel, sub_zero] using (h q hq).sub (hdiff q)
  · simpa only [sub_add_cancel, zero_add] using (hdiff q).add (h q hq)

/--
info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.distinctPrimePair_loss_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms distinctPrimePair_loss_bounds

/--
info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.positiveGapPCC_iff_inghamDistinctPrimePairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_inghamDistinctPrimePairs

end RiemannResearch.Analysis.MontgomeryPositiveGap
