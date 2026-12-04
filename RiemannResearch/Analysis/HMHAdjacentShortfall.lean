import RiemannResearch.Analysis.ActualVoidGapShortfall
import RiemannResearch.Analysis.InghamMovingBandDistinctOrdinates
import RiemannResearch.Analysis.ActualDistinctLocalLaw

/-!
# The adjacent tie contribution to empirical hit coverage

Each adjacent tie contributes the full strike, uniformly down to arbitrary
moving positive widths. Removing this contribution leaves a lower partial
moment over strictly positive gaps and the two endpoint payoffs.
-/

noncomputable section
open Filter Asymptotics Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryPositiveGap ActualZeroCollisionCertificate
open OrdinateCollisionCertificate

/-- Unnormalized shortfall of the strictly positive genuine adjacent gaps. -/
def positiveAdjacentShortfall (T r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Ncount 0 T - 1),
    if 0 < cutoffGap T i then max (r - unfoldedAugmentedGap T (i + 1)) 0 else 0

/-- Every actual zero adjacent gap contributes one strike, regardless of the
multiplicity elsewhere in the same ordinate fibre. -/
theorem genuineGapShortfall_split_ties (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    genuineGapShortfall T r = r * (zeroInteriorGapCount T : ℝ) +
      positiveAdjacentShortfall T r := by
  classical
  have hrow (i : ℕ) : max (r - unfoldedAugmentedGap T (i+1)) 0 =
      r * (if cutoffGap T i = 0 then (1 : ℝ) else 0) +
      (if 0 < cutoffGap T i then max (r - unfoldedAugmentedGap T (i+1)) 0 else 0) := by
    by_cases h : cutoffGap T i = 0
    · have hz : unfoldedAugmentedGap T (i+1) = 0 := by
        change unfoldingScale T * cutoffGap T i = 0
        rw [h, mul_zero]
      simp [hz, h, max_eq_left hr]
    · have hp := lt_of_le_of_ne (cutoffGap_nonneg T i) (Ne.symm h)
      simp [h, hp]
  unfold genuineGapShortfall positiveAdjacentShortfall
  conv_lhs => arg 2; ext i; rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  simp only [zeroInteriorGapCount, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Exact normalized first-order deficit. The boundary counts the initial and
terminal segments, which are absent from the genuine adjacent gaps. -/
theorem hitDeficit_split_ties {A T r : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hr : 0 < r) :
    1 - (T * unfoldingScale T) * containedHitFraction A T r / ((Ncount 0 T : ℝ) * r) =
      (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ) +
      positiveAdjacentShortfall T r / ((Ncount 0 T : ℝ) * r) +
      boundaryGapShortfall T r / ((Ncount 0 T : ℝ) * r) := by
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  let D := T * unfoldingScale T
  have hD : D ≠ 0 := (mul_pos (zero_lt_one.trans hT)
    (div_pos (Real.log_pos hT) (by positivity : 0 < 2 * Real.pi))).ne'
  have h := genuineGapShortfall_eq_void hA hb hT hN hr.le
  rw [genuineGapShortfall_split_ties T hr.le] at h
  change r * _ + _ = D * (_ - 1) + _ * r - _ at h
  change 1 - D * (1 - r / D - unfoldedVoid A T r) / _ = _
  have hx : D * (1 - r / D - unfoldedVoid A T r) = D - r - D * unfoldedVoid A T r := by
    field_simp [hD]
  rw [hx]
  field_simp [hn, hr.ne']
  nlinarith only [h]

/-- Width-uniform price of removing adjacent ties and the two boundary gaps.
The excess counts ordered pairs, with the self-pairs removed. -/
theorem hitDeficit_sub_positiveAdjacent_bounds {A T r : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 1 < T) (hN : 0 < Ncount 0 T) (hr : 0 < r) :
    let e := 1 - (T * unfoldingScale T) * containedHitFraction A T r / ((Ncount 0 T : ℝ) * r) -
      positiveAdjacentShortfall T r / ((Ncount 0 T : ℝ) * r)
    0 ≤ e ∧ e ≤ ((occurrenceExcess (copyOrdinate T) : ℝ) / 2 + 2) / (Ncount 0 T : ℝ) := by
  dsimp only
  rw [hitDeficit_split_ties hA hb hT hN hr]
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
  have hbnd := boundaryGapShortfall_bounds hT hN hr.le
  have hzero := twice_retainedZeroGapCount_le_orderedExcess T Finset.univ
  rw [retainedZeroGapCount_univ] at hzero
  have hz : (2 : ℝ) * zeroInteriorGapCount T ≤ occurrenceExcess (copyOrdinate T) := by
    exact_mod_cast hzero
  have hpart : boundaryGapShortfall T r / ((Ncount 0 T : ℝ) * r) ≤ 2 / (Ncount 0 T : ℝ) := by
    apply (div_le_iff₀ (mul_pos hn hr)).2
    simpa only [← mul_assoc, div_mul_cancel₀ _ hn.ne'] using hbnd.2
  rw [add_div]
  constructor
  · linarith only [div_nonneg (Nat.cast_nonneg (zeroInteriorGapCount T)) hn.le,
      div_nonneg hbnd.1 (mul_nonneg hn.le hr.le)]
  · have ht := div_le_div_of_nonneg_right (show (zeroInteriorGapCount T : ℝ) ≤
        (occurrenceExcess (copyOrdinate T) : ℝ) / 2 by linarith only [hz]) hn.le
    linarith only [hpart, ht]

private theorem zeroInteriorFraction_tendsto_of_hmh
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    Tendsto (fun T : ℝ => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _
    (horizontalMultiplicity_iff_excess_ratio.mp hm)
  filter_upwards with T
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := twice_retainedZeroGapCount_le_orderedExcess T Finset.univ
  rw [retainedZeroGapCount_univ] at h
  exact_mod_cast (show zeroInteriorGapCount T ≤ occurrenceExcess (copyOrdinate T) by omega)

theorem tendsto_inv_actualOccurrenceCount :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)⁻¹) atTop (𝓝 0) := by
  have ht := tendsto_height_div_count.mul tendsto_inv_atTop_zero
  simp only [zero_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  field_simp [ht.ne']

private theorem boundaryRelative_tendsto {r : ℝ → ℝ}
    (hr : ∀ᶠ T : ℝ in atTop, 0 < r T) :
    Tendsto (fun T : ℝ => boundaryGapShortfall T (r T) / ((Ncount 0 T : ℝ) * r T))
      atTop (𝓝 0) := by
  have hh := tendsto_inv_actualOccurrenceCount
  have hu := hh.const_mul 2
  simp only [mul_zero] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hr] with T ht hn hr
    exact div_nonneg (boundaryGapShortfall_bounds ht hn hr.le).1 (by positivity)
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hr] with T ht hn hr
    have hn' : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    calc
      _ ≤ (2 * r T) / ((Ncount 0 T : ℝ) * r T) :=
        div_le_div_of_nonneg_right (boundaryGapShortfall_bounds ht hn hr.le).2 (by positivity)
      _ = _ := by field_simp [hn', hr.ne']

/-- HMH removes precisely the tie contribution relative to every eventual
positive strike. The two boundary payoffs also vanish after normalization. -/
theorem hitDeficit_sub_positiveAdjacent_tendsto_of_hmh {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) {r : ℝ → ℝ} (hr : ∀ᶠ T : ℝ in atTop, 0 < r T)
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    Tendsto (fun T : ℝ =>
      (1 - (T * unfoldingScale T) * containedHitFraction A T (r T) / ((Ncount 0 T : ℝ) * r T))
        - positiveAdjacentShortfall T (r T) / ((Ncount 0 T : ℝ) * r T))
      atTop (𝓝 0) := by
  have h := (zeroInteriorFraction_tendsto_of_hmh hm).add (boundaryRelative_tendsto hr)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hr] with T ht hn hw
  rw [hitDeficit_split_ties hA hb ht hn hw]
  ring

open AdjacentShortfallPairBound SinePalmGapBlockSieve

/-- Each genuine adjacent gap below the inclusive strike provides its own
distinct labelled pair. Its payoff is at most one strike. -/
theorem genuineGapShortfall_div_le_firstCoeff {T r : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hr : 0 < r) :
    genuineGapShortfall T r / ((Ncount 0 T : ℝ) * r) ≤ firstUnfoldedCoeff T r := by
  classical
  let N := Ncount 0 T
  let x := unfoldedLabel T
  let I := Finset.range (N-1)
  have hrow (i : ℕ) (hi : i ∈ I) : max (r - unfoldedAugmentedGap T (i+1)) 0 ≤
      laterCount x N i r * r := by
    have hi' : i+1 < N := by have := Finset.mem_range.mp hi; omega
    have he : unfoldedAugmentedGap T (i+1) = x (i+1) - x i := by
      simp [x, unfoldedLabel, unfoldedAugmentedGap, augmentedCutoffGap, augmentedGapStart, mul_sub]
    have hge : 0 ≤ unfoldedAugmentedGap T (i+1) :=
      mul_nonneg (div_nonneg (Real.log_pos hT).le (by positivity : 0 ≤ 2*Real.pi))
        (cutoffGap_nonneg T i)
    by_cases h : unfoldedAugmentedGap T (i+1) ≤ r
    · have hmem : i+1 ∈ (Finset.range N).filter (fun j => i < j ∧ x j - x i ≤ r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi', by omega, he ▸ h⟩
      have hone : 1 ≤ laterCount x N i r := by
        unfold laterCount
        exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
      calc
        _ ≤ r := max_le (sub_le_self r hge) hr.le
        _ = 1 * r := (one_mul r).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hone hr.le
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
      unfold laterCount
      positivity
  have H := Finset.sum_le_sum (s := I) hrow
  rw [← Finset.sum_mul] at H
  have hs : ∑ i ∈ I, laterCount x N i r ≤ ∑ i ∈ Finset.range N, laterCount x N i r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
      (fun i _ _ => by unfold laterCount; positivity)
  have H' := H.trans (mul_le_mul_of_nonneg_right hs hr.le)
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [actual_pairMass T r hT, pairMass]
  change _ / ((N : ℝ) * r) ≤ (∑ i ∈ Finset.range N, laterCount x N i r) / N
  apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hN) hr)).mpr
  calc
    _ ≤ (∑ i ∈ Finset.range N, laterCount x N i r) * r := H'
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hn]

/-- Finite converse to the row-moment coverage upper bound. -/
theorem hitDeficit_bounds_firstCoeff {A T r : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hr : 0 < r) :
    0 ≤ 1 - (T * unfoldingScale T) * containedHitFraction A T r / ((Ncount 0 T : ℝ) * r) ∧
    1 - (T * unfoldingScale T) * containedHitFraction A T r / ((Ncount 0 T : ℝ) * r) ≤
      firstUnfoldedCoeff T r + 2 / (Ncount 0 T : ℝ) := by
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have he := hitDeficit_split_ties hA hb hT hN hr
  have hsum : (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ) +
        positiveAdjacentShortfall T r / ((Ncount 0 T : ℝ) * r) =
        genuineGapShortfall T r / ((Ncount 0 T : ℝ) * r) := by
    rw [genuineGapShortfall_split_ties T hr.le]
    field_simp [hn, hr.ne']
  rw [hsum] at he
  rw [he]
  have hbnd := boundaryGapShortfall_bounds hT hN hr.le
  constructor
  · apply add_nonneg
    · exact div_nonneg (Finset.sum_nonneg fun i _ => le_max_right _ _) (by positivity)
    · exact div_nonneg hbnd.1 (by positivity)
  · apply add_le_add (genuineGapShortfall_div_le_firstCoeff hT hN hr)
    calc
      _ ≤ (2*r) / ((Ncount 0 T : ℝ) * r) := div_le_div_of_nonneg_right hbnd.2 (by positivity)
      _ = _ := by field_simp [hn, hr.ne']

open ActualDistinctWindowDensity TranslatedZeroWindow MeasureTheory Set

/-- HMH gives the full mean of the actual unit-window count on the retained
distinct heights whenever the deleted occurrences have density zero. -/
theorem retainedDistinctUnitMean_of_hmh (s : (T : ℝ) → Finset (Copies T))
    (hdel : Tendsto (fun T : ℝ => ((Finset.univ \ s T).card : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 0))
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    Tendsto (fun T : ℝ => centerMean (T * unfoldingScale T)
      (windowCount (position (fun t => unfoldingScale T * t) T)
        (representatives T (s T)) 0 1)) atTop (𝓝 1) := by
  classical
  have hd := (retainedDistinctOrdinateDensity_iff_zeroGaps s hdel).2
    (squeeze_zero' (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall fun T => div_le_div_of_nonneg_right
        (by exact_mod_cast (retainedZeroGapCount_deletion T (s T)).1) (Nat.cast_nonneg _))
      (zeroInteriorFraction_tendsto_of_hmh hm))
  have hscale : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hnorm : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  obtain ⟨A,hA,_,hbase⟩ := exists_empty_lower_landau_cutoff
  have h := hd.mul hnorm
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos,
    hscale.eventually_ge_atTop (1 / A)] with T ht hn hmin
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have hlo : 1 ≤ unfoldingScale T * A := (div_le_iff₀ hA).mp hmin
  let p := position (fun t => unfoldingScale T * t) T
  have inside (c : Copies T) : Icc (p c - 1) (p c - 0) ⊆ Icc 0 (T * unfoldingScale T) := by
    have hlo' := mul_le_mul_of_nonneg_left (width_below_copies (T := T) hbase le_rfl c) hL.le
    have hup := mul_le_mul_of_nonneg_left (mem_cutoff.mp c.1.property).2.2 hL.le
    change Icc (unfoldingScale T * c.1.1.im - 1) (unfoldingScale T * c.1.1.im - 0) ⊆ _
    apply Icc_subset_Icc <;> linarith
  have hvol (c : Copies T) : volume.real (Icc (p c - 1) (p c - 0) ∩
      Icc 0 (T * unfoldingScale T)) = 1 := by
    rw [inter_eq_left.mpr (inside c), Real.volume_real_Icc]
    simp
  change _ = centerMean _ (windowCount p _ 0 1)
  rw [translatedWindow_count_exact]
  simp only [hvol, Finset.sum_const, nsmul_eq_mul, mul_one, representatives_card,
    retainedDistinctOrdinates]
  have hn' : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn']

end RiemannResearch.Analysis.PrimeCountingWindow
