import RiemannResearch.Analysis.DyadicFirstGapContourTransform

/-!
# The fixed-width signed contour average for dyadic forward gaps

Every occurrence in (T,2*T] is a root. Its successor is the next global
label. The internal block omits the final root. The width q and the gaps
in this file are in unfolded units.
The outgoing-label formula follows the signed detector coverage note, §4.
-/

noncomputable section
open MeasureTheory Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.SignedCoverageTail

open ActualZeroOrdinate AriasRodgersHeight AriasRodgersSpacing ThreePrimeFirstGap DyadicFirstGapContour

/-- Relative shortfall of a forward gap at unfolded width q. -/
def shortfall (q g : ℝ) : ℝ := max (q - g) 0 / q

theorem shortfall_eq_triangle {q : ℝ} (hq : 0 < q) (g : ℝ) :
    shortfall q g = max (1 - g / q) 0 := by
  by_cases hg : g ≤ q
  · have hr : 0 ≤ 1 - g / q := sub_nonneg.mpr ((div_le_one hq).2 hg)
    rw [shortfall, max_eq_left (sub_nonneg.mpr hg), max_eq_left hr,
      sub_div, div_self hq.ne']
  · have hr : 1 - g / q ≤ 0 := sub_nonpos.mpr ((one_le_div hq).2 (le_of_not_ge hg))
    rw [shortfall, max_eq_right (sub_nonpos.mpr (le_of_not_ge hg)),
      max_eq_right hr, zero_div]

private theorem gap_nonnegative {T : ℝ} (hT : 1 < T) (j : ℕ) : 0 ≤ gap T j := by
  have hm : Monotone ordinate := fun i k hik =>
    (ordinate_le_iff_count i _).mpr (hik.trans_lt ((ordinate_le_iff_count k _).mp le_rfl))
  exact mul_nonneg (DyadicAnchoredSinePairs.scale_pos hT).le
    (sub_nonneg.mpr (hm (Nat.le_succ j)))

private theorem card_block_roots {T : ℝ} (hT : 0 ≤ T) :
    (dyadicGapStarts T).card = Ncount T (2 * T) := by
  have he := Ncount_add (a := 0) (b := T) hT (show T ≤ 2 * T by linarith)
  simp [dyadicGapStarts, he]

/-- Integrating signed survival recovers the truncated lengths, also when
a zero has several occurrence labels. This unnormalized version covers an
empty block. -/
theorem signedTail_integral_add_shortfall {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    (∫ u in (0 : ℝ)..q, signedTail T u) +
      (∑ j ∈ dyadicGapStarts T, max (q - gap T j) 0) =
      (Ncount T (2 * T) : ℝ) * q := by
  have h := FiniteStrictTail.integral_tail_add_shortfall (dyadicGapStarts T)
    (gap T) hq (fun j _ => gap_nonnegative hT j)
  simpa only [signedTail_eq hT, card_block_roots (zero_lt_one.trans hT).le] using h

/-- For a nonempty block the empirical mean is divided by the number of
occurrences. The raw strict-tail integral is divided by width times count. -/
theorem mean_shortfall_eq_signedTail {T q : ℝ} (hT : 1 < T) (hq : 0 < q)
    (hD : 0 < Ncount T (2 * T)) :
    (∑ j ∈ dyadicGapStarts T, shortfall q (gap T j)) / (Ncount T (2 * T) : ℝ) =
      1 - (∫ u in (0 : ℝ)..q, signedTail T u) / (q * (Ncount T (2 * T) : ℝ)) := by
  have h := signedTail_integral_add_shortfall hT hq.le
  have hD' : (Ncount T (2 * T) : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have he :
      (∑ j ∈ dyadicGapStarts T, max (q - gap T j) 0) =
        q * (Ncount T (2 * T) : ℝ) - (∫ u in (0 : ℝ)..q, signedTail T u) := by
    linarith only [h, mul_comm q (Ncount T (2 * T) : ℝ)]
  simp only [shortfall, ← Finset.sum_div]
  rw [div_div, he, sub_div, div_self (mul_ne_zero hq.ne' hD')]

/-- The internal root set deletes the last label in (T,2*T]. -/
def internalRoots (T : ℝ) : Finset ℕ :=
  (dyadicGapStarts T).erase (Ncount 0 (2 * T) - 1)

/-- The last in-block occurrence belongs to (T,2T], and its next global
occurrence is strictly above the inclusive upper endpoint. -/
theorem last_gap_straddles_upper {T : ℝ} (hT : 0 ≤ T) (hD : 0 < Ncount T (2*T)) :
    let j := Ncount 0 (2*T) - 1
    (T < ordinate j ∧ ordinate j ≤ 2*T) ∧ 2*T < ordinate (j+1) := by
  have he := Ncount_add (a := 0) (b := T) hT (show T ≤ 2*T by linarith)
  constructor
  · apply mem_dyadicGapStarts_iff.mp
    apply Finset.mem_Ico.mpr
    omega
  · apply lt_of_not_ge
    rw [ordinate_le_iff_count]
    omega

theorem global_eq_internal_add_last {T : ℝ} (hT : 1 < T)
    (hD : 0 < Ncount T (2 * T)) (q : ℝ) :
    (∑ j ∈ dyadicGapStarts T, shortfall q (gap T j)) =
      (∑ j ∈ internalRoots T, shortfall q (gap T j)) +
        shortfall q (gap T (Ncount 0 (2 * T) - 1)) := by
  have h0 : 0 ≤ T := (zero_lt_one.trans hT).le
  have he := Ncount_add (a := 0) (b := T) h0 (show T ≤ 2 * T by linarith)
  have hj : Ncount 0 (2 * T) - 1 ∈ dyadicGapStarts T := by
    apply Finset.mem_Ico.mpr
    constructor <;> omega
  exact (Finset.sum_erase_add _ _ hj).symm

/-- Keeping D_T as the divisor in both conventions, the boundary correction
is nonnegative and is at most one occurrence divided by D_T. -/
theorem last_correction_bounds {T q : ℝ} (hT : 1 < T) (hq : 0 < q) (j : ℕ) :
    0 ≤ shortfall q (gap T j) / (Ncount T (2 * T) : ℝ) ∧
      shortfall q (gap T j) / (Ncount T (2 * T) : ℝ) ≤
        1 / (Ncount T (2 * T) : ℝ) := by
  have hn : (0 : ℝ) ≤ Ncount T (2 * T) := Nat.cast_nonneg _
  constructor
  · exact div_nonneg (div_nonneg (le_max_right _ _) hq.le) hn
  · apply div_le_div_of_nonneg_right _ hn
    apply (div_le_one hq).2
    exact max_le (sub_le_self _ (gap_nonnegative hT j)) hq.le

end RiemannResearch.Analysis.SignedCoverageTail
