import RiemannResearch.Analysis.SinePalmFirstContourCoefficient
import RiemannResearch.Analysis.FujiiRowMomentProvider

/-!
# Bounding inclusive pair counts by the adjacent-gap shortfall

For sorted labels, a row with any short pair begins with a short adjacent
gap. Cauchy--Schwarz bounds the complete pair count using the second moment
of the number of later neighbours inside one unit. The shortfall averages
only genuine adjacent gaps. Repeated ordinates give zero gaps.
-/

noncomputable section
open scoped BigOperators
open Zeta23

namespace RiemannResearch.Analysis.AdjacentShortfallPairBound

/-- Number of later labels within the inclusive width, as a real number. -/
def laterCount (x : ℕ → ℝ) (N i : ℕ) (q : ℝ) : ℝ :=
  (((Finset.range N).filter fun j => i < j ∧ x j - x i ≤ q).card : ℝ)

def pairMass (x : ℕ → ℝ) (N : ℕ) (q : ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, laterCount x N i q) / N

def unitRowSecondMoment (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, laterCount x N i 1 ^ 2) / N

private def shortAnchor (x : ℕ → ℝ) (N i : ℕ) (q : ℝ) : ℝ :=
  if i+1 < N ∧ x (i+1) - x i ≤ q then 1 else 0

/-- The empirical lower partial moment of order one, with denominator the number
of labels and no terminal padding gap. -/
def adjacentShortfall (x : ℕ → ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, if i+1 < N then max (r - (x (i+1) - x i)) 0 else 0) / N

private theorem laterCount_le_anchor (x : ℕ → ℝ) (hx : Monotone x)
    (N i : ℕ) {q : ℝ} (hq : q ≤ 1) :
    laterCount x N i q ≤ shortAnchor x N i q * laterCount x N i 1 := by
  classical
  by_cases ha : i+1 < N ∧ x (i+1) - x i ≤ q
  · simp only [shortAnchor, if_pos ha, one_mul, laterCount]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjN, hij, hgap⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjN, hij, hgap.trans hq⟩
  · have he : ((Finset.range N).filter fun j => i < j ∧ x j - x i ≤ q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hjN, hij, hgap⟩ := Finset.mem_filter.mp hj
      have hs : i+1 ≤ j := hij
      exact ha ⟨lt_of_le_of_lt hs (Finset.mem_range.mp hjN),
        (sub_le_sub_right (hx hs) _).trans hgap⟩
    simp only [laterCount, he, Finset.card_empty, Nat.cast_zero, shortAnchor, if_neg ha,
      zero_mul, le_refl]

private theorem shortAnchor_sq (x : ℕ → ℝ) (N i : ℕ) (q : ℝ) :
    shortAnchor x N i q ^ 2 = shortAnchor x N i q := by
  unfold shortAnchor
  split <;> norm_num

private theorem pairMass_sq_le (x : ℕ → ℝ) (hx : Monotone x)
    (N : ℕ) {q : ℝ} (hq : q ≤ 1) :
    pairMass x N q ^ 2 ≤
      ((∑ i ∈ Finset.range N, shortAnchor x N i q) / N) * unitRowSecondMoment x N := by
  have hsum := Finset.sum_le_sum (s := Finset.range N)
    (fun i _ => laterCount_le_anchor x hx N i hq)
  have hnon : 0 ≤ ∑ i ∈ Finset.range N, laterCount x N i q := by
    unfold laterCount
    positivity
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun i => shortAnchor x N i q) (fun i => laterCount x N i 1)
  simp only [shortAnchor_sq] at hc
  have hsq := (pow_le_pow_left₀ hnon hsum 2).trans hc
  rw [pairMass, div_pow, unitRowSecondMoment, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right hsq (sq_nonneg _)

private theorem anchor_shortfall (x : ℕ → ℝ) (N : ℕ) (q r : ℝ) :
    ((∑ i ∈ Finset.range N, shortAnchor x N i q) / N) * (r-q) ≤
      adjacentShortfall x N r := by
  have bound (i : ℕ) : shortAnchor x N i q * (r-q) ≤
      (if i+1 < N then max (r - (x (i+1) - x i)) 0 else 0) := by
    by_cases hi : i+1 < N
    · by_cases hg : x (i+1) - x i ≤ q
      · simp only [shortAnchor, if_pos (And.intro hi hg), if_pos hi, one_mul]
        exact (sub_le_sub_left hg r).trans (le_max_left _ _)
      · simp [shortAnchor, hi, hg]
    · simp [shortAnchor, hi]
  rw [div_mul_eq_mul_div, Finset.sum_mul, adjacentShortfall]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => bound i)) (Nat.cast_nonneg _)

/-- All distinct unordered pairs, ties included. The larger width only enters the
adjacent-gap payoff. The row moment is evaluated at the fixed unit width. -/
theorem pairMass_sq_mul_le_adjacentShortfall (x : ℕ → ℝ) (hx : Monotone x)
    (N : ℕ) {q r : ℝ} (hq : q ≤ 1) (hqr : q ≤ r) :
    pairMass x N q ^ 2 * (r-q) ≤ unitRowSecondMoment x N * adjacentShortfall x N r := by
  have hm : 0 ≤ unitRowSecondMoment x N := by
    unfold unitRowSecondMoment
    positivity
  calc
    _ ≤ (((∑ i ∈ Finset.range N, shortAnchor x N i q) / N) *
        unitRowSecondMoment x N) * (r-q) :=
      mul_le_mul_of_nonneg_right (pairMass_sq_le x hx N hq) (sub_nonneg.mpr hqr)
    _ = unitRowSecondMoment x N * (((∑ i ∈ Finset.range N, shortAnchor x N i q) / N) *
        (r-q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (anchor_shortfall x N q r) hm

open ActualZeroOrdinate SinePalmGapBlockSieve MontgomeryPositiveGap PrimeCountingWindow

/-- The sorted coordinates use exactly the scale of the first contour coefficient. -/
def unfoldedLabel (T : ℝ) (i : ℕ) : ℝ := unfoldingScale T * cutoffOrdinate T i

theorem actual_pairMass (T q : ℝ) (hT : 1 < T) :
    firstUnfoldedCoeff T q = pairMass (unfoldedLabel T) (Ncount 0 T) q := by
  classical
  have hs : 0 < unfoldingScale T := by
    exact div_pos (Real.log_pos hT) (by positivity)
  have hrow (i : ℕ) :
      (∑ j ∈ Finset.range (Ncount 0 T),
        if i < j ∧ cutoffOrdinate T j ≤ cutoffOrdinate T i + q / unfoldingScale T
          then (1 : ℕ) else 0) =
      ((Finset.range (Ncount 0 T)).filter fun j =>
        i < j ∧ unfoldedLabel T j - unfoldedLabel T i ≤ q).card := by
    rw [← Finset.card_filter]
    congr 1
    apply Finset.filter_congr
    intro j _
    apply and_congr_right
    intro _
    rw [unfoldedLabel, unfoldedLabel, ← mul_sub, mul_comm (unfoldingScale T),
      ← le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  have hc := first_candidates_card T (q / unfoldingScale T)
  simp_rw [hrow] at hc
  unfold firstUnfoldedCoeff actualCoeff pairMass laterCount
  simp [hc]

/-- A finite bound for the actual tie-inclusive coefficient with no asymptotic input. -/
theorem actual_firstCoeff_sq_mul_le_adjacentShortfall {T q r : ℝ} (hT : 1 < T)
    (hq : q ≤ 1) (hqr : q ≤ r) :
    firstUnfoldedCoeff T q ^ 2 * (r-q) ≤
      unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) *
        adjacentShortfall (unfoldedLabel T) (Ncount 0 T) r := by
  rw [actual_pairMass T q hT]
  apply pairMass_sq_mul_le_adjacentShortfall _ _ _ hq hqr
  have hs : 0 ≤ unfoldingScale T := by
    exact (div_pos (Real.log_pos hT) (by positivity)).le
  exact fun i j hij => mul_le_mul_of_nonneg_left (cutoffOrdinate_monotone T hij) hs

/-- A budget for the adjacent shortfall gives an arbitrary target rate for the
actual pair count. It may be applied separately at each shrinking width. -/
theorem actual_firstCoeff_le_of_shortfallBudget {T q r η : ℝ} (hT : 1 < T)
    (hq : q ≤ 1) (hqr : q < r) (hη : 0 ≤ η)
    (hbudget : unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) *
      adjacentShortfall (unfoldedLabel T) (Ncount 0 T) r ≤ η ^ 2 * (r - q)) :
    firstUnfoldedCoeff T q ≤ η := by
  have h := (actual_firstCoeff_sq_mul_le_adjacentShortfall hT hq hqr.le).trans hbudget
  have hs := (mul_le_mul_iff_left₀ (sub_pos.mpr hqr)).mp h
  nlinarith

open MontgomeryExceptionalPairs ActualMontgomeryExceptionalPairs MicroscopicRankCover Filter

/-- The unit-width indicator is bounded by a constant multiple of the Cauchy
weight on each chronological row, including all equal-height labels. -/
theorem unitRowSecondMoment_le_cauchy {T : ℝ} (hT : 1 < T) :
    unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) ≤
      (1 + (2*Real.pi)^2)^2 * ∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ *
        (rowMass Finset.univ (gapWeight T) i)^2 := by
  classical
  let K : ℝ := 1 + (2*Real.pi)^2
  let w (a b : ℝ) := 1 / (1 + ((a-b)*Real.log T)^2)
  let S (a : ℝ) := ∑ c : Copies T, w a (copyOrdinate T c)
  have hrow (i : ℕ) : laterCount (unfoldedLabel T) (Ncount 0 T) i 1 ≤
      K * S (cutoffOrdinate T i) := by
    have hS : S (cutoffOrdinate T i) =
        ∑ j ∈ Finset.range (Ncount 0 T), w (cutoffOrdinate T i) (cutoffOrdinate T j) :=
      (cutoffOrdinate_sum T _).symm
    rw [hS, Finset.mul_sum]
    unfold laterCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i < j ∧ unfoldedLabel T j - unfoldedLabel T i ≤ 1
    · simp only [if_pos h]
      let d := (cutoffOrdinate T j - cutoffOrdinate T i) * Real.log T
      have hd : 0 ≤ d :=
        mul_nonneg (sub_nonneg.mpr (cutoffOrdinate_monotone T h.1.le)) (Real.log_pos hT).le
      have he : d = (unfoldedLabel T j - unfoldedLabel T i) * (2*Real.pi) := by
        dsimp [d, unfoldedLabel, unfoldingScale]
        field_simp [Real.pi_ne_zero]
        <;> ring
      have hu : d ≤ 2*Real.pi := by
        rw [he]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h.2
          (by positivity : 0 ≤ 2*Real.pi)
      have hsq : ((cutoffOrdinate T i - cutoffOrdinate T j) * Real.log T)^2 = d^2 := by
        dsimp only [d]
        ring
      dsimp only [w]
      rw [hsq, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
      exact add_le_add le_rfl (pow_le_pow_left₀ hd hu 2)
    · simp only [if_neg h]
      dsimp only [w,K]
      positivity
  have hraw := Finset.sum_le_sum (s := Finset.range (Ncount 0 T)) (fun i _ =>
    pow_le_pow_left₀ (show 0 ≤ laterCount (unfoldedLabel T) (Ncount 0 T) i 1 by
      unfold laterCount
      positivity) (hrow i) 2)
  simp only [mul_pow] at hraw
  rw [← Finset.mul_sum, cutoffOrdinate_sum T (fun a => S a ^ 2)] at hraw
  have hs := div_le_div_of_nonneg_right hraw (Nat.cast_nonneg (α := ℝ) (Ncount 0 T))
  change _ / (Ncount 0 T : ℝ) ≤ K^2 * ∑ i : Copies T, (Ncount 0 T : ℝ)⁻¹ *
    (rowMass Finset.univ (gapWeight T) i)^2
  rw [← Finset.mul_sum]
  refine hs.trans_eq ?_
  have hident (i : Copies T) : S (copyOrdinate T i) = rowMass Finset.univ (gapWeight T) i := rfl
  simp_rw [hident]
  ring

/-- The repository's fixed translated count moment of order three gives a
height-uniform bound on the row factor in the adjacent shortfall inequality. -/
theorem bounded_unitRowSecondMoment_of_thirdWindow
    (hwin : BoundedRankWindowMoment (1 / Real.pi) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) ≤ C := by
  obtain ⟨C,hC,hbound⟩ := microscopic_rowMoment_of_windowMoment 1 hwin
  refine ⟨(1+(2*Real.pi)^2)^2*C, by positivity, ?_⟩
  filter_upwards [hbound,eventually_gt_atTop (1 : ℝ)] with T hb hT
  exact (unitRowSecondMoment_le_cauchy hT).trans
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

end RiemannResearch.Analysis.AdjacentShortfallPairBound
