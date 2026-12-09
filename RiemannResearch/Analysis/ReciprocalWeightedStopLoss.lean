import RiemannResearch.Analysis.ReciprocalWeightedMarkedZeros
import RiemannResearch.Analysis.FiniteStrictTail

/-!
# Reciprocal-weighted stop loss of the horizontal mark

The loss of each occurrence is weighted by the reciprocal square of its
height. The normalization is the full mass W, even at finite cutoffs.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ReciprocalWeightedZeros

open ActualZeroOrdinate

private theorem mark_le_half (c : PositiveCopies) : mark c ≤ 1 / 2 :=
  (displacement_lt_half (mem_cutoff_iff_zeta.mpr
    ⟨c.1.property.1, height_pos c, le_rfl⟩)).le

/-- Per-occurrence stop-loss payoff at horizontal strike a. -/
def markPayoff (a : ℝ) (c : PositiveCopies) : ℝ := max (mark c - a) 0

private theorem payoff_summable (a : ℝ) :
    Summable (fun c => markPayoff a c * weight c) :=
  .of_nonneg_of_le
    (fun c => mul_nonneg (le_max_right _ _) (weight_pos c).le)
    (fun c => mul_le_mul_of_nonneg_right
      (max_le_max (sub_le_sub_right (mark_le_half c) a) le_rfl) (weight_pos c).le)
    (weight_summable.mul_left (max (1/2 - a) 0))

/-- Global stop loss with full reciprocal-square normalization. -/
def weightedStopLoss (a : ℝ) : ℝ := (∑' c, markPayoff a c * weight c) / W

/-- Prefix of the same stop loss, with the same denominator. -/
def prefixStopLoss (T a : ℝ) : ℝ := (∑ c ∈ through T, markPayoff a c * weight c) / W

/-- Omission above T costs at most the remaining reciprocal mass times
the largest possible payoff. -/
theorem stopLoss_truncation (T a : ℝ) :
    0 ≤ weightedStopLoss a - prefixStopLoss T a ∧
      weightedStopLoss a - prefixStopLoss T a ≤ max (1/2 - a) 0 * tailMass T / W := by
  classical
  let E := fun c : PositiveCopies =>
    if T < height c then markPayoff a c * weight c else 0
  have he : weightedStopLoss a - prefixStopLoss T a = (∑' c, E c) / W := by
    rw [weightedStopLoss, partition_sum (payoff_summable a) T, add_div]
    unfold prefixStopLoss
    ring
  have hE : Summable E := (payoff_summable a).indicator {c | T < height c}
  have hw := (weight_summable.indicator {c | T < height c}).mul_left (max (1/2 - a) 0)
  have hlo (c : PositiveCopies) : 0 ≤ E c := by
    dsimp only [E]
    split_ifs
    · exact mul_nonneg (le_max_right _ _) (weight_pos c).le
    · exact le_rfl
  have hhi : (∑' c, E c) ≤ max (1/2 - a) 0 * tailMass T := by
    rw [tailMass, ← tsum_mul_left]
    apply hE.tsum_le_tsum _ hw
    intro c
    by_cases hc : T < height c
    · simpa [Set.indicator, E, hc, markPayoff] using mul_le_mul_of_nonneg_right
        (max_le_max (sub_le_sub_right (mark_le_half c) a) (le_refl (0 : ℝ)))
        (weight_pos c).le
    · simp [E, hc]
  rw [he]
  exact ⟨div_nonneg (tsum_nonneg hlo) W_pos.le, div_le_div_of_nonneg_right hhi W_pos.le⟩

/-- Any observed occurrence gives its own lower bound, uniformly in all larger
cutoffs. In particular a fixed off-line zero is visible at low strikes. -/
theorem atom_payoff_le_prefixStopLoss (c : PositiveCopies) {T : ℝ}
    (hc : height c ≤ T) (a : ℝ) :
    markPayoff a c * weight c / W ≤ prefixStopLoss T a := by
  classical
  unfold prefixStopLoss
  exact div_le_div_of_nonneg_right (Finset.single_le_sum
    (f := fun c => markPayoff a c * weight c)
    (fun b _ => mul_nonneg (le_max_right _ _) (weight_pos b).le) (mem_through.mpr hc)) W_pos.le

private theorem mark_pos_of_charge_ne_zero {c : PositiveCopies} (hc : charge c ≠ 0) :
    0 < mark c := by
  apply abs_pos.mpr
  intro he
  apply hc
  unfold charge
  rw [he, zero_pow (by decide : (2:ℕ) ≠ 0)]

private theorem eventually_half_atom_le_prefixStopLoss (a : ℝ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) {c : PositiveCopies} (hp : 0 < mark c) :
    ∀ᶠ T : ℝ in atTop, (mark c / 2) * weight c / W ≤ prefixStopLoss T (a T) := by
  filter_upwards [eventually_ge_atTop (height c),
    ha.eventually_lt_const (half_pos hp)] with T ht hat
  apply le_trans _ (atom_payoff_le_prefixStopLoss c ht (a T))
  apply div_le_div_of_nonneg_right _ W_pos.le
  apply mul_le_mul_of_nonneg_right _ (weight_pos c).le
  exact (show mark c / 2 ≤ mark c - a T by linarith).trans (le_max_left _ _)

/-- A shrinking strike preserves every fixed witness. Convergence of the
absolute weighted stop loss to zero is a pointwise RH criterion. -/
theorem prefixStopLoss_tendsto_zero_iff_RH (a : ℝ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hn : ∀ᶠ T : ℝ in atTop, 0 ≤ a T) :
    Tendsto (fun T : ℝ => prefixStopLoss T (a T)) atTop (𝓝 0) ↔ RiemannHypothesis := by
  rw [← energy_zero_iff_RH, energy_zero_iff_all]
  constructor
  · intro h c
    by_contra hc
    have hp := mark_pos_of_charge_ne_zero hc
    have hzero := ge_of_tendsto h (eventually_half_atom_le_prefixStopLoss a ha hp)
    exact (not_le_of_gt (div_pos (mul_pos (half_pos hp) (weight_pos c)) W_pos)) hzero
  · intro h
    apply tendsto_const_nhds.congr'
    filter_upwards [hn] with T hT
    symm
    unfold prefixStopLoss
    rw [Finset.sum_eq_zero]
    · simp
    · intro c _
      have hc : mark c = 0 := by
        have he := h c
        simpa [charge, mark, sq_eq_zero_iff, abs_eq_zero] using he
      simp [markPayoff, hc, hT]

/-- Cofinal smallness at a shrinking strike already detects every fixed zero. -/
theorem prefixStopLoss_cofinal_iff_RH (a : ℝ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hn : ∀ᶠ T : ℝ in atTop, 0 ≤ a T) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ in atTop, prefixStopLoss T (a T) < ε) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply energy_zero_iff_RH.mp
    apply energy_zero_iff_all.mpr
    intro c
    by_contra hc
    have hp := mark_pos_of_charge_ne_zero hc
    have hε : 0 < (mark c / 2) * weight c / W :=
      div_pos (mul_pos (half_pos hp) (weight_pos c)) W_pos
    obtain ⟨T, hlt, hge⟩ :=
      ((h _ hε).and_eventually (eventually_half_atom_le_prefixStopLoss a ha hp)).exists
    exact (not_lt_of_ge hge) hlt
  · intro h ε hε
    exact (((prefixStopLoss_tendsto_zero_iff_RH a ha hn).mpr h).eventually_lt_const hε).frequently

/-- Weighted strict exterior count. For a nonnegative strike the reflection
in the critical line pairs the two sides with equal weights. -/
def weightedStrictTail (T x : ℝ) : ℝ :=
  ∑ c ∈ through T, if x < mark c then weight c else 0

/-- The finite stop loss is the integral of the weighted strict exterior count. -/
theorem prefixStopLoss_eq_integral (T a : ℝ) (ha : a ≤ 1 / 2) :
    prefixStopLoss T a = (∫ x in a..(1/2 : ℝ), weightedStrictTail T x) / W := by
  unfold prefixStopLoss weightedStrictTail
  congr 1
  rw [intervalIntegral.integral_finsetSum (fun c _ =>
    FiniteStrictTail.intervalIntegrable_strict_cut (fun _ => weight c) continuous_const
      a (1/2) (mark c))]
  apply Finset.sum_congr rfl
  intro c _
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => x * weight c) (weight c) t := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (weight c)
  rw [FiniteStrictTail.integral_strict_cut _ (fun _ => weight c) continuous_const hd
    a (1/2) (mark c) ha (mark_le_half c), markPayoff]
  by_cases hc : a < mark c
  · rw [if_pos hc, max_eq_left (sub_nonneg.mpr hc.le)]
    ring
  · rw [if_neg hc, max_eq_right (sub_nonpos.mpr (le_of_not_gt hc)), zero_mul]

#print axioms stopLoss_truncation
#print axioms prefixStopLoss_tendsto_zero_iff_RH
#print axioms prefixStopLoss_cofinal_iff_RH
#print axioms prefixStopLoss_eq_integral

end RiemannResearch.Analysis.ReciprocalWeightedZeros
