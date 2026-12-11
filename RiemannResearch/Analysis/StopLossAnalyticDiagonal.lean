import RiemannResearch.Analysis.HMHMicroscopicStopLoss
import RiemannResearch.Analysis.ReflectedFejerMultiplicity

/-! # The analytic diagonal in the actual zero-pair stop-loss

Removing positive gaps from the unordered pair stop-loss leaves all tied
labels. Subtracting pairs of different copies of the same complex zero
isolates distinct complex zeros at the same ordinate. Every reflected
off-line pair contributes at every larger prefix, regardless of the strike.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology Asymptotics

namespace RiemannResearch.Analysis.PrimeCountingWindow

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open SinePalmGapBlockSieve MontgomeryFormFactor MontgomeryPositiveGap

/-- The unordered stop-loss is per occurrence. Multiplication by twice the
prefix count restores ordered pairs. The subtracted real difference counts
different copies belonging to the same analytic zero. -/
def correctedTieStopLoss (T q : ℝ) : ℝ :=
  (2 * (Ncount 0 T : ℝ)) * ((pairStopLoss T q - strictPairStopLoss T q) / q) -
    ((analyticPairCount T : ℝ) - (Ncount 0 T : ℝ))

private theorem count_add_ties (T : ℝ) :
    actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) := by
  simpa only [actualCollision, card_copies] using
    occurrenceCollision_eq_card_add_excess (copyOrdinate T)

/-- Exact finite identity with the analytic self-pairs removed. -/
theorem correctedTieStopLoss_eq {T q : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 < q) : correctedTieStopLoss T q = (distinctZeroCollision T : ℝ) := by
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have cancel (a : ℝ) : (2 * (Ncount 0 T : ℝ)) * (a / (2 * (Ncount 0 T : ℝ))) = a := by
    field_simp [hn]
  rw [correctedTieStopLoss, pairStopLoss_sub_strict_div hT hN hq, firstCoeffTieMass, cancel]
  have h : Ncount 0 T + occurrenceExcess (copyOrdinate T) =
      analyticPairCount T + distinctZeroCollision T :=
    (count_add_ties T).symm.trans (collision_eq_analytic_add_distinctZeroCollision T)
  have hc : (Ncount 0 T : ℝ) + occurrenceExcess (copyOrdinate T) =
      (analyticPairCount T : ℝ) + distinctZeroCollision T := by exact_mod_cast h
  linarith only [hc]

/-- A hypothetical off-line zero of order m gives a floor of 2m² at every
later cutoff, simultaneously for all positive strikes. -/
theorem reflected_floor_correctedTieStopLoss {T : ℝ} {ρ : ℂ} (hT : 1 < T)
    (hρ : ρ ∈ cutoff T) (hoff : ρ.re ≠ 1 / 2) {q : ℝ} (hq : 0 < q) :
    2 * (zeroMult ρ : ℝ)^2 ≤ correctedTieStopLoss T q := by
  have hN : 0 < Ncount 0 T := by
    rw [count_eq_sum]
    exact (multiplicity_pos hρ).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hρ)
  rw [correctedTieStopLoss_eq hT hN hq]
  exact_mod_cast two_mul_mult_sq_le_distinctZeroCollision hρ hoff

/-- At a nonempty prefix, the threshold allows arbitrary analytic
multiplicities on the critical line. -/
theorem correctedTieStopLoss_lt_two_iff {T q : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hq : 0 < q) :
    correctedTieStopLoss T q < 2 ↔ ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
  rw [correctedTieStopLoss_eq hT hN hq]
  constructor
  · intro h ρ hρ
    by_contra hoff
    have htwo : (2 : ℝ) ≤ distinctZeroCollision T := by
      exact_mod_cast two_le_distinctZeroCollision_of_off_line hρ hoff
    exact (not_lt_of_ge htwo) h
  · intro hall
    have ha := (collision_eq_analyticPairCount_iff T).mpr hall
    have hb := collision_eq_analytic_add_distinctZeroCollision T
    have hzero : distinctZeroCollision T = 0 := by omega
    simp [hzero]

/-- Any cofinal prefix schedule and any eventually positive moving strike
give the same absolute, unnormalized RH certificate. -/
theorem frequently_correctedTieStopLoss_lt_two_iff_RH (T q : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) (hq : ∀ᶠ j in atTop, 0 < q j) :
    (∃ᶠ j in atTop, correctedTieStopLoss (T j) (q j) < 2) ↔ RiemannHypothesis := by
  have hcrit := cofinal_fejer_critical_line_iff.symm.trans cofinal_fejer_critical_line_iff_RH
  rw [← hcrit]
  have hp := hT.eventually_gt_atTop 1
  have hn := hT.eventually eventually_count_pos
  constructor
  · intro h H ρ hρ
    obtain ⟨j, hj, hheight, ht, hcount, hstrike⟩ :=
      (h.and_eventually ((hT.eventually_ge_atTop H).and (hp.and (hn.and hq)))).exists
    obtain ⟨hz, hi, hh⟩ := mem_cutoff.mp hρ
    exact (correctedTieStopLoss_lt_two_iff ht hcount hstrike).mp hj ρ
      (mem_cutoff.mpr ⟨hz, hi, hh.trans hheight⟩)
  · intro hall
    apply Filter.Eventually.frequently
    filter_upwards [hp, hn, hq] with j ht hcount hstrike
    exact (correctedTieStopLoss_lt_two_iff ht hcount hstrike).mpr (hall (T j))

/-- The distinct-zero tie statistic is bounded by the full factorial tie excess. -/
theorem distinctZeroCollision_le_ties (T : ℝ) :
    distinctZeroCollision T ≤ occurrenceExcess (copyOrdinate T) := by
  have hA : Ncount 0 T ≤ analyticPairCount T := by
    rw [count_eq_sum, analyticPairCount_eq_sum_sq]
    apply Finset.sum_le_sum
    intro ρ hρ
    simpa only [pow_two] using Nat.le_mul_of_pos_right (zeroMult ρ) (multiplicity_pos hρ)
  have h := count_add_ties T
  have h' := collision_eq_analytic_add_distinctZeroCollision T
  omega

/-- HMH only controls the corrected statistic divided by the prefix count. -/
theorem correctedTieStopLoss_div_count_of_hmh
    (h : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ)))
    (q : ℝ → ℝ) (hq : ∀ᶠ T in atTop, 0 < q T) :
    Tendsto (fun T => correctedTieStopLoss T (q T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hsmall := horizontalMultiplicity_iff_excess_ratio.mp h
  apply squeeze_zero' _ _ hsmall
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hq] with T ht hn hh
    rw [correctedTieStopLoss_eq ht hn hh]
    positivity
  · filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hq] with T ht hn hh
    rw [correctedTieStopLoss_eq ht hn hh]
    exact div_le_div_of_nonneg_right (by exact_mod_cast distinctZeroCollision_le_ties T)
      (Nat.cast_nonneg _)

end RiemannResearch.Analysis.PrimeCountingWindow
