import RiemannResearch.Analysis.ActualVoidGapTransfer
import RiemannResearch.Analysis.AdjacentShortfallPairBound

/-! # Lower partial moments of genuine consecutive gaps from the signed prime void

The strike and the gaps use the same global microscopic scale. The exact
finite identity separates the first and last incomplete segments of the
height interval. A repeated ordinate contributes its full strike to the
lower partial moment. The normalization error tends to zero at each fixed
strike independently of the existence of a limiting void probability.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryPositiveGap RiemannResearch.ZeroOrdinateStopLoss

/-- Unnormalized lower partial moment over genuinely consecutive zero labels. -/
def genuineGapShortfall (T q : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Ncount 0 T - 1), max (q - unfoldedAugmentedGap T (i + 1)) 0

/-- The shortfalls of the two boundary segments in the globally unfolded interval. -/
def boundaryGapShortfall (T q : ℝ) : ℝ :=
  max (q - unfoldedAugmentedGap T 0) 0 + max (q - unfoldedAugmentedGap T (Ncount 0 T)) 0

private theorem sum_augmentedGap_prefix (T : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), augmentedCutoffGap T i = cutoffOrdinate T n := by
  induction n with
  | zero => simp [augmentedCutoffGap, augmentedGapStart]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [augmentedCutoffGap, augmentedGapStart]

theorem boundaryGapShortfall_bounds {T q : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 ≤ q) :
    0 ≤ boundaryGapShortfall T q ∧ boundaryGapShortfall T q ≤ 2 * q := by
  have hs : 0 ≤ unfoldingScale T := (div_pos (Real.log_pos hT) (by positivity : 0 < 2 * Real.pi)).le
  have hg (i : ℕ) : 0 ≤ unfoldedAugmentedGap T i := by
    apply mul_nonneg hs
    cases i with
    | zero =>
      simpa [augmentedCutoffGap, augmentedGapStart] using (cutoffOrdinate_bounds hN).1.le
    | succ j =>
      exact sub_nonneg.mpr (cutoffOrdinate_monotone T (Nat.le_succ j))
  refine ⟨add_nonneg (le_max_right _ _) (le_max_right _ _), ?_⟩
  have row (i : ℕ) : max (q - unfoldedAugmentedGap T i) 0 ≤ q :=
    max_le (sub_le_self _ (hg _)) hq
  unfold boundaryGapShortfall
  linarith [row 0, row (Ncount 0 T)]

/-- Exact stop-loss/put parity with the initial and terminal shortfalls displayed. -/
theorem genuineGapShortfall_eq_void {A T q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hq : 0 ≤ q) :
    genuineGapShortfall T q =
      T * unfoldingScale T * (unfoldedVoid A T q - 1) +
        ((Ncount 0 T : ℝ) + 1) * q - boundaryGapShortfall T q := by
  let I := Finset.range (Ncount 0 T + 1)
  let g := unfoldedAugmentedGap T
  have hlen : ∑ i ∈ I, g i = T * unfoldingScale T := by
    unfold I g unfoldedAugmentedGap
    rw [← Finset.mul_sum, sum_augmentedGap_prefix, cutoffOrdinate_at_count, mul_comm]
  have hsplit : ∑ i ∈ I, max (q - g i) 0 = genuineGapShortfall T q + boundaryGapShortfall T q := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    unfold I g genuineGapShortfall boundaryGapShortfall
    rw [hn, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.succ_sub_one]
    ring
  have he (i : ℕ) : max (q-g i) 0 = max (g i-q) 0 + q - g i := by
    cases le_total (g i) q with
    | inl h => rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    | inr h => rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have hh := Finset.sum_congr (s₁ := I) rfl (fun i _ => he i)
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, hlen] at hh
  have hc : ∑ _i ∈ I, q = ((Ncount 0 T : ℝ) + 1) * q := by simp [I]
  rw [hc] at hh
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hv := unfoldedVoid_eq_stopLoss hA hb hT hq
  have hmul := (eq_div_iff (mul_pos (zero_lt_one.trans hT) hs).ne').mp hv
  change unfoldedVoid A T q * (T * unfoldingScale T) = ∑ i ∈ I, max (g i-q) 0 at hmul
  rw [← hmul] at hh
  linarith only [hh]

/-- The normalization and the two endpoints contribute a vanishing difference at fixed strike.
This comparison requires no conjectural local spacing law. -/
theorem genuineGapShortfall_div_length_sub_void_tendsto {A q : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => genuineGapShortfall T q / (T * unfoldingScale T) -
      (unfoldedVoid A T q + q - 1)) atTop (𝓝 0) := by
  let D := fun T : ℝ => T * unfoldingScale T
  have hs : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hD : Tendsto (fun T => (D T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_atTop₀ hs)
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / D T) atTop (𝓝 1) := by
    simpa only [D, unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have hbd : Tendsto (fun T : ℝ => boundaryGapShortfall T q / D T) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun T : ℝ => (2*q) * (D T)⁻¹) _ _
      (by simpa only [mul_zero] using hD.const_mul (2*q))
    · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
      exact div_nonneg (boundaryGapShortfall_bounds hT hN hq).1
        (mul_nonneg (by linarith) (div_nonneg (Real.log_pos hT).le (by positivity)))
    · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (boundaryGapShortfall_bounds hT hN hq).2
        (inv_nonneg.mpr (mul_nonneg (by linarith) (div_nonneg (Real.log_pos hT).le (by positivity))))
  have hh := (((hn.add hD).sub_const 1).mul_const q).sub hbd
  simp only [add_zero, sub_self, zero_mul, sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
  rw [genuineGapShortfall_eq_void hA hb hT hN hq]
  have hlen : D T ≠ 0 := (mul_pos (zero_lt_one.trans hT)
    (div_pos (Real.log_pos hT) (by positivity : 0 < 2 * Real.pi))).ne'
  change (((Ncount 0 T : ℝ) / D T + (D T)⁻¹) - 1) * q - boundaryGapShortfall T q / D T =
    (D T * (unfoldedVoid A T q - 1) + ((Ncount 0 T : ℝ) + 1) * q - boundaryGapShortfall T q) /
      D T - (unfoldedVoid A T q + q - 1)
  field_simp [hlen] <;> ring

#print axioms genuineGapShortfall_eq_void
#print axioms genuineGapShortfall_div_length_sub_void_tendsto

end RiemannResearch.Analysis.PrimeCountingWindow

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryPositiveGap AdjacentShortfallPairBound SinePalmGapBlockSieve

private theorem adjacentShortfall_eq_genuineGapShortfall (T r : ℝ) :
    adjacentShortfall (unfoldedLabel T) (Ncount 0 T) r =
      genuineGapShortfall T r / (Ncount 0 T : ℝ) := by
  unfold adjacentShortfall genuineGapShortfall
  generalize Ncount 0 T = n
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, Finset.sum_range_succ, lt_irrefl, if_false, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [if_pos (show i+1 < n+1 by omega)]
    simp [unfoldedLabel, unfoldedAugmentedGap, augmentedCutoffGap, augmentedGapStart, mul_sub]

/-- A finite upper bound on the inclusive all-pairs count from the actual
signed-contour void probability and the unit row second moment. -/
theorem firstCoeff_sq_le_signedVoidBudget {A T q r : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hqr : q ≤ r) :
    firstUnfoldedCoeff T q ^ 2 * (r-q) ≤
      unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) *
        ((T * unfoldingScale T * (unfoldedVoid A T r - 1) +
          ((Ncount 0 T : ℝ) + 1) * r) / (Ncount 0 T : ℝ)) := by
  have h := actual_firstCoeff_sq_mul_le_adjacentShortfall hT hq1 hqr
  rw [adjacentShortfall_eq_genuineGapShortfall,
    genuineGapShortfall_eq_void hA hb hT hN (hq.trans hqr)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold unitRowSecondMoment; positivity)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sub_le_self _ (boundaryGapShortfall_bounds hT hN (hq.trans hqr)).1

/-- A relative deficit δ in first-order window coverage suffices at strike
2q. The squared inclusive count is at most twice the unit row moment bound
times δ, allowing an arbitrarily slow approach to full coverage. -/
theorem firstCoeff_sq_le_of_signedVoidCoverage {A T q C δ : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (hrow : unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) ≤ C)
    (hcover : ((Ncount 0 T : ℝ) + 1) * (2*q) - (Ncount 0 T : ℝ) * (2*q) * δ ≤
      T * unfoldingScale T * (1 - unfoldedVoid A T (2*q))) :
    firstUnfoldedCoeff T q ^ 2 ≤ 2*C*δ := by
  have hm : 0 ≤ unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) := by
    unfold unitRowSecondMoment
    positivity
  have hnorm : (T * unfoldingScale T * (unfoldedVoid A T (2*q) - 1) +
      ((Ncount 0 T : ℝ) + 1) * (2*q)) / (Ncount 0 T : ℝ) ≤ (2*q)*δ := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ) < Ncount 0 T)).2
    nlinarith only [hcover]
  have h := (firstCoeff_sq_le_signedVoidBudget hA hb hT hN hq.le hq1
      (show q ≤ 2*q by linarith)).trans
    ((mul_le_mul_of_nonneg_left hnorm hm).trans
      (mul_le_mul_of_nonneg_right hrow (mul_nonneg (by linarith) hδ)))
  apply (mul_le_mul_iff_left₀ hq).mp
  nlinarith only [h]

/-- Fraction of all starting locations giving a contained nonempty window,
for 0 ≤ r ≤ T times the unfolding scale. Removing r/D excludes starts
past the last admissible left endpoint. -/
def containedHitFraction (A T r : ℝ) : ℝ :=
  1 - r / (T * unfoldingScale T) - unfoldedVoid A T r

/-- Near full first-order hit coverage bounds the true tie-inclusive count. -/
theorem firstCoeff_sq_le_of_hitFraction {A T q C δ : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (hrow : unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) ≤ C)
    (hhit : (1-δ) * (Ncount 0 T : ℝ) * (2*q) ≤
      T * unfoldingScale T * containedHitFraction A T (2*q)) :
    firstUnfoldedCoeff T q ^ 2 ≤ 2*C*δ := by
  apply firstCoeff_sq_le_of_signedVoidCoverage hA hb hT hN hq hq1 hδ hrow
  have hD : T * unfoldingScale T ≠ 0 :=
    (mul_pos (zero_lt_one.trans hT) (div_pos (Real.log_pos hT) (by positivity))).ne'
  unfold containedHitFraction at hhit
  have hcancel : T * unfoldingScale T * (2*q/(T * unfoldingScale T)) = 2*q := by
    rw [mul_comm, div_mul_cancel₀ _ hD]
  nlinarith only [hhit, hcancel]

#print axioms firstCoeff_sq_le_of_hitFraction

end RiemannResearch.Analysis.PrimeCountingWindow
