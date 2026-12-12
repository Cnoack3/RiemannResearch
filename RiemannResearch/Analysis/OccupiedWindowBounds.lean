import RiemannResearch.Analysis.OccupiedWindowParity
import RiemannResearch.Analysis.ActualZeroHeightTransfer
import RiemannResearch.Analysis.SignedCoverageRanks
import RiemannResearch.Analysis.PrimeMellinSlidingEnergy
import RiemannResearch.Analysis.FixedRankContour
import RiemannResearch.Analysis.DyadicAnchoredSinePairs

/-!
# Lower bounds on the measure of occupied windows

The local count bound is unconditional. The stronger estimate takes only
an upper bound on the translated second moment at unit unfolded width.
For the external moment input see Arias de Reyna and Rodgers, arXiv:2311.13441,
Corollary 35 (Fujii). The proof of that input is not used here.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FixedRankContour
open ActualZeroOrdinate SignedOccurrenceSlidingDetector MontgomeryPositiveGap
open SignedCoverageRanks PrimeMellinSlidingEnergy

/-- The local Riemann--von Mangoldt estimate bounds the maximum number of
labels in a window of physical length at most two. -/
theorem population_ceiling :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T h t : ℝ, 0 ≤ T → h ≤ 2 →
      population T h t ≤ 2 * C * Real.log (2 * T + 4) := by
  obtain ⟨C,hC,hwin⟩ := exists_shortWindow_count_bound
  refine ⟨C,hC,fun T h t ht hh => ?_⟩
  let a := max t T
  let b := max a (min (t+h) (2 * T))
  have ha : 0 ≤ a := ht.trans (le_max_right t T)
  have hab : a ≤ b := le_max_left _ _
  have hb : b ≤ a+2 := max_le (by linarith) ((min_le_left _ _).trans
    (add_le_add (le_max_left t T) hh))
  rw [population, count_eq_clipped_counts zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty ht]
  change (Ncount 0 b : ℝ) - Ncount 0 a ≤ _
  rcases le_total a (2 * T) with ha'|ha'
  · rw [Ncount_add ha hab, Nat.cast_add, add_sub_cancel_left]
    exact (hwin a b ha hab hb).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (by linarith)) (by linarith))
  · rw [show b = a from max_eq_left ((min_le_right _ _).trans ha'), sub_self]
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))

/-- An unconditional lower bound for the actual occupied measure, uniform
up to two physical height units. -/
theorem occupied_lower :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 2 * unfoldingScale T →
      q / (2 * C * Real.log (2 * T + 4)) ≤ occupiedMass T q := by
  obtain ⟨C,hC,hwin⟩ := population_ceiling
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), DyadicAnchoredSinePairs.block_mass_pos]
    with T ht hm q hq hu
  have ht0 := (zero_lt_one.trans ht).le
  have hs := DyadicAnchoredSinePairs.scale_pos ht
  rw [DyadicAnchoredSinePairs.block_mass ht0] at hm
  have he := potential_zeroStrike zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty ht hm hq
  let M := 2 * C * Real.log (2 * T + 4)
  let h := q / unfoldingScale T
  have hp : 0 < M := mul_pos (by linarith) (Real.log_pos (by linarith))
  have hh : h ≤ 2 := (div_le_iff₀ hs).mpr hu
  have hi (t : ℝ) : population T h t ≤ M * hit T h t := by
    unfold hit
    split_ifs with e
    · rw [mul_one]; exact hwin T h t ht0 hh
    · rw [mul_zero]; exact le_of_not_gt e
  have hi' := integral_mono (integrable_population T h) ((integrable_hit ht0 h).const_mul M) hi
  rw [integral_const_mul] at hi'
  have hn (t : ℝ) : 0 ≤ population T h t :=
    (hit_bounds ht0 h t).1.trans (hit_bounds ht0 h t).2
  have eq : unfoldingScale T * (∫ t, population T h t) / (Ncount T (2 * T) : ℝ) = q := by
    unfold potential at he
    simp only [Nat.cast_zero, sub_zero] at he
    change unfoldingScale T * (∫ t, max (population T h t) 0) / _ = q at he
    have hl (t : ℝ) : max (population T h t) 0 = population T h t := max_eq_left (hn t)
    simp_rw [hl] at he
    exact he
  rw [div_le_iff₀ hp, occupiedMass_eq ht0]
  apply eq.ge.trans
  change _ ≤ unfoldingScale T * (∫ t, hit T h t) / (Ncount T (2 * T) : ℝ) * M
  rw [div_mul_eq_mul_div, mul_assoc, mul_comm _ M]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi' hs.le) hm.le

/-- Raw second moment in the same normalization as occupiedMass. -/
def squareMass (T q : ℝ) : ℝ :=
  unfoldingScale T * (∫ t, population T (q / unfoldingScale T) t ^ 2) /
    (Ncount T (2 * T) : ℝ)

/-- Exact quadratic remainder on the occupied set. -/
def squareRemainder (T q a : ℝ) : ℝ :=
  unfoldingScale T * (∫ t, (population T (q / unfoldingScale T) t -
    a * hit T (q / unfoldingScale T) t)^2) / (Ncount T (2 * T) : ℝ)

theorem square_identity {T q : ℝ} (ht : 1 < T) (hm : 0 < (Ncount T (2 * T) : ℝ))
    (hq : 0 ≤ q) (a : ℝ) :
    squareRemainder T q a = squareMass T q - 2*a*q + a^2 * occupiedMass T q := by
  have ht0 := (zero_lt_one.trans ht).le
  let h := q / unfoldingScale T
  have hi := integrable_population T h
  have hi2 : Integrable (fun t => population T h t ^ 2) := slidingJump_sq_integrable _ _ _
  have hj := integrable_hit ht0 h
  have he (t : ℝ) : (population T h t - a * hit T h t)^2 =
      population T h t ^ 2 - 2*a * population T h t + a^2 * hit T h t := by
    have hn := (hit_bounds ht0 h t).1.trans (hit_bounds ht0 h t).2
    unfold hit
    split_ifs with hu
    · ring
    · rw [le_antisymm (le_of_not_gt hu) hn]; ring
  have hf : unfoldingScale T * (∫ t, population T h t) / (Ncount T (2 * T) : ℝ) = q := by
    have hz := potential_zeroStrike zero_lt_one
      ActualZeroReciprocalConstant.cutoff_one_empty ht hm hq
    unfold potential at hz
    simp only [Nat.cast_zero, sub_zero] at hz
    change unfoldingScale T * (∫ t, max (population T h t) 0) / _ = q at hz
    have hl (t : ℝ) : max (population T h t) 0 = population T h t :=
      max_eq_left ((hit_bounds ht0 h t).1.trans (hit_bounds ht0 h t).2)
    simp_rw [hl] at hz
    exact hz
  rw [squareRemainder, squareMass, occupiedMass_eq ht0]
  dsimp only [h] at he hf hi hi2 hj
  simp_rw [he]
  have his : Integrable (fun t => population T (q / unfoldingScale T) t ^ 2 -
      2*a * population T (q / unfoldingScale T) t) := hi2.sub (hi.const_mul (2*a))
  rw [integral_add his (hj.const_mul (a^2)),
    integral_sub hi2 (hi.const_mul (2*a)), integral_const_mul, integral_const_mul]
  linear_combination -2 * a * hf

theorem occupiedMass_min {T q : ℝ} (ht : 1 < T) (hm : 0 < (Ncount T (2 * T) : ℝ))
    (hq : 0 ≤ q) :
    occupiedMass T q =
      (q + ∑ j ∈ roots T 1, min q (distance T 1 j)) / (Ncount T (2 * T) : ℝ) := by
  have ht0 := (zero_lt_one.trans ht).le
  have hb := ActualZeroReciprocalConstant.cutoff_one_empty
  have he := Ncount_add (a := 0) (b := T) ht0 (show T ≤ 2 * T by linarith)
  have hn : 1 ≤ Ncount T (2 * T) := Nat.cast_pos.mp hm
  have hr : (roots T 1).card = Ncount T (2 * T) - 1 := by
    rw [roots, Nat.card_Ico]; omega
  rw [occupiedMass, potential_zeroStrike zero_lt_one hb ht hm hq,
    potential_eq zero_lt_one hb ht]
  have eq (j : ℕ) : max (q - distance T 1 j) 0 = q - min q (distance T 1 j) := by
    rcases le_total q (distance T 1 j) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hr, Nat.cast_sub hn, Nat.cast_one]
  field_simp
  ring

theorem occupiedMass_scale {T q : ℝ} (ht : 1 < T) (hm : 0 < (Ncount T (2 * T) : ℝ))
    (hq : 0 ≤ q) :
    min q 1 * occupiedMass T 1 ≤ occupiedMass T q := by
  rw [occupiedMass_min ht hm zero_le_one, occupiedMass_min ht hm hq, ← mul_div_assoc,
    mul_add, mul_one, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (add_le_add (min_le_left _ _) (Finset.sum_le_sum ?_)) hm.le
  intro j _
  have hd : 0 ≤ distance T 1 j :=
    mul_nonneg (DyadicAnchoredSinePairs.scale_pos ht).le
      (sub_nonneg.mpr (ord_mono (Nat.le_add_right j 1)))
  exact le_min ((mul_le_of_le_one_right (le_min hq zero_le_one) (min_le_left _ _)).trans
    (min_le_left _ _)) ((mul_le_of_le_one_left (le_min zero_le_one hd) (min_le_right _ _)).trans
      (min_le_right _ _))

theorem occupied_of_unit_second {B : ℝ} (hB : 0 < B)
    (h : ∀ᶠ T : ℝ in atTop, squareMass T 1 ≤ B) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q → min q 1 / B ≤ occupiedMass T q := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), DyadicAnchoredSinePairs.block_mass_pos, h]
    with T ht hm hs q hq
  rw [DyadicAnchoredSinePairs.block_mass (zero_lt_one.trans ht).le] at hm
  have hr : 0 ≤ squareRemainder T 1 B :=
    div_nonneg (mul_nonneg (DyadicAnchoredSinePairs.scale_pos ht).le
      (integral_nonneg (fun t => sq_nonneg _))) hm.le
  rw [square_identity ht hm zero_le_one] at hr
  have hu : 1 / B ≤ occupiedMass T 1 := by
    apply (div_le_iff₀ hB).mpr
    apply le_of_mul_le_mul_left _ hB
    linarith
  rw [div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left hu (le_min hq zero_le_one)).trans (occupiedMass_scale ht hm hq)

/-- info: 'RiemannResearch.Analysis.FixedRankContour.occupied_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occupied_lower

/-- info: 'RiemannResearch.Analysis.FixedRankContour.square_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_identity

/-- info: 'RiemannResearch.Analysis.FixedRankContour.occupied_of_unit_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occupied_of_unit_second

end RiemannResearch.Analysis.FixedRankContour
