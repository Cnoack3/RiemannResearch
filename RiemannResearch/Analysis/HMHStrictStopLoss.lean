import RiemannResearch.Analysis.DyadicHMHContour
import RiemannResearch.Analysis.HMHMicroscopicStopLoss
import RiemannResearch.Analysis.MontgomeryGapIntegratedCriterion
import RiemannResearch.Analysis.GLSSZeroCounts

/-!
# A strictly positive-gap stop-loss test for horizontal multiplicity

The strike is fixed before the height tends to infinity. Equal-height pairs
are omitted from the payoff in the lower test. The short-window upper input
comes from Fujii on paper via Goldston, Lee, Schettler and Suriajaya, Part I,
Propositions 1 and 2 and equation (6.2), <https://arxiv.org/abs/2503.15449>.
The lower estimate for the strictly positive payoff is open. This criterion
does not assume the sine pair law.
-/

noncomputable section
open Filter MeasureTheory Asymptotics Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.HMHStrictStopLoss
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap PrimeCountingWindow SinePalmGapBlockSieve ActualZeroWindowVariance

/-- The strictly positive-gap payoff divided by the density main term. -/
def strictPayoff (T q : ℝ) : ℝ :=
  ((Ncount 0 T : ℝ) / unfoldedCutoff T) * strictPairStopLoss T q

theorem strictPayoff_eq_integral {T : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T) (q : ℝ) :
    strictPayoff T q = ∫ x in (0 : ℝ)..q, positiveGapMass T x := by
  have hU : unfoldedCutoff T ≠ 0 :=
    (div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)).ne'
  have hn : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold strictPayoff strictPairStopLoss
  field_simp [hU, hn]

/-- A lower bound with arbitrarily small linear slack at each fixed large
strike. The same height threshold need not work for different strikes. -/
def StrictStopLossLower : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    q^2 - (1+ε)*q ≤ 2 * strictPayoff T q

local notation "HMH" =>
  ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
    ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ)))

private theorem hmh_iff_main_collision :
    HMH ↔ Tendsto (fun T : ℝ => (actualCollision T : ℝ)/(T*Real.log T/(2*Real.pi)))
      atTop (𝓝 1) := by
  let M := fun T : ℝ => T * Real.log T / (2 * Real.pi)
  have hn : (fun T : ℝ => (Ncount 0 T : ℝ)) ~[atTop] M :=
    isEquivalent_of_tendsto_one tendsto_count_div_mainTerm
  have hM : ∀ᶠ T : ℝ in atTop, M T ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact (div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)).ne'
  constructor
  · intro h
    have hh := (isEquivalent_iff_tendsto_one hM).mp (h.trans hn)
    change Tendsto (fun T : ℝ => (∑ τ ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T τ : ℝ)^2) / M T) atTop (𝓝 1) at hh
    simpa only [actualCollision_eq_sum_multiplicity_sq, Nat.cast_sum, Nat.cast_pow] using hh
  · intro h
    have hc := isEquivalent_of_tendsto_one (u := fun T : ℝ => (actualCollision T : ℝ))
      (v := M) h
    simpa only [actualCollision_eq_sum_multiplicity_sq, Nat.cast_sum, Nat.cast_pow] using
      hc.trans hn.symm

/-- The short-window estimate already supplies a quadratic lower bound with
some linear loss. Improving its coefficient to one with arbitrarily small
slack is the remaining problem. -/
theorem strict_stopLoss_coarse_lower (hwindow : ShortWindowSecondMomentUpper) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℝ, 1 ≤ q → ∀ᶠ T : ℝ in atTop,
      q^2 - K*q ≤ 2 * strictPayoff T q := by
  obtain ⟨r, hr, hsmall⟩ := hwindow 1 zero_lt_one
  have hr0 := zero_lt_one.trans_le hr
  refine ⟨r+2, by linarith, ?_⟩
  intro q hq
  have hq0 := zero_lt_one.trans_le hq
  filter_upwards [hsmall, eventually_physicalTriangle_ge_sq_sub hq0 hq0,
    eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hW hQ hT hn
  have hI : 0 ≤ ∫ x in (0 : ℝ)..r, positiveGapMass T x :=
    intervalIntegral.integral_nonneg hr0.le (fun x _ => positiveGapMass_nonneg hT x)
  rw [physicalTriangle_eq_collision_add_positive_gaps hT hr0.le] at hW
  have hC : (actualCollision T : ℝ)/(T*Real.log T/(2*Real.pi)) ≤ r+1 := by
    apply le_of_mul_le_mul_left _ hr0
    nlinarith only [hW, hI]
  have hh := mul_le_mul_of_nonneg_left hC hq0.le
  rw [physicalTriangle_eq_collision_add_positive_gaps hT hq0.le] at hQ
  rw [strictPayoff_eq_integral hT hn]
  nlinarith only [hQ, hh]

/-- The lower test is necessary by the unconditional lower second moment.
With the one-sided short-window upper estimate it also suffices. -/
theorem hmh_iff_strict_stopLoss_lower (hwindow : ShortWindowSecondMomentUpper) :
    HMH ↔ StrictStopLossLower := by
  rw [hmh_iff_main_collision]
  constructor
  · intro h q hq ε hε
    have hq0 := zero_lt_one.trans_le hq
    have hεq := mul_pos (half_pos hε) hq0
    filter_upwards [eventually_physicalTriangle_ge_sq_sub hq0 hεq,
      h.eventually_lt_const (lt_add_of_pos_right 1 (half_pos hε)),
      eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hW hC hT hn
    rw [strictPayoff_eq_integral hT hn]
    rw [physicalTriangle_eq_collision_add_positive_gaps hT hq0.le] at hW
    have hh := mul_le_mul_of_nonneg_left hC.le hq0.le
    nlinarith only [hW, hh]
  · intro hs
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [tendsto_count_div_mainTerm.eventually_const_lt ha,
        eventually_gt_atTop (1 : ℝ)] with T hn hT
      have hle : Ncount 0 T ≤ actualCollision T := by
        rw [actualCollision_eq_count_add_excess]
        omega
      exact hn.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hle)
        (div_nonneg (mul_nonneg (zero_le_one.trans hT.le) (Real.log_nonneg hT.le))
          (by positivity)))
    · intro b hb
      let ε := (b-1)/3
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨q, hq, hw⟩ := hwindow ε hε
      have hq0 := zero_lt_one.trans_le hq
      filter_upwards [hw, hs q hq ε hε, eventually_gt_atTop (1 : ℝ),
        eventually_count_pos] with T hW hS hT hn
      rw [physicalTriangle_eq_collision_add_positive_gaps hT hq0.le] at hW
      rw [strictPayoff_eq_integral hT hn] at hS
      have hc : (actualCollision T : ℝ)/(T*Real.log T/(2*Real.pi)) ≤ 1 + 2*ε := by
        apply le_of_mul_le_mul_left _ hq0
        nlinarith only [hW, hS]
      exact hc.trans_lt (by dsimp [ε]; linarith)

/-- Uniform in the strike, including arbitrary moving positive strikes. -/
theorem stopLoss_spread_central_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q →
      |2 * ((pairStopLoss T q - strictPairStopLoss T q) / q) -
        normalizedTiesOn T (centralStrip T (3 * Real.log (Real.log T)))| ≤ C / Real.log T := by
  obtain ⟨C, hC, hs⟩ := eventually_ties_outside_three_loglog
  refine ⟨C, hC, ?_⟩
  filter_upwards [hs, eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T he hT hn q hq
  rw [pairStopLoss_sub_strict_div hT hn hq]
  have hj : 2 * firstCoeffTieMass T =
      (occurrenceExcess (copyOrdinate T) : ℝ)/(Ncount 0 T : ℝ) := by
    have hn' : (Ncount 0 T : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold firstCoeffTieMass
    field_simp [hn'] <;> ring
  simpa only [hj] using he

/-- The conclusion is joint simplicity and criticality for the actual labels. -/
theorem density_of_strict_stopLoss_lower (hf : FujiiArgumentIncrementUpper)
    (hs : StrictStopLossLower) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ))
      atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2*T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2*T) : ℝ)) atTop (𝓝 1) := by
  have hm := (hmh_iff_strict_stopLoss_lower (shortWindowUpper_of_fujiiArgumentIncrement hf)).mpr hs
  have hh := (DyadicHMHContour.hmh_iff_signed_jump.mp hm).sub_const 1
  rw [sub_self] at hh
  apply DyadicAnchoredSinePairs.simpleCritical_of_dyadic_ties
  exact hh.congr' (DyadicHMHContour.eventually_ties_eq_horizontal.mono fun _ h => h.symm)

#print axioms strict_stopLoss_coarse_lower
#print axioms hmh_iff_strict_stopLoss_lower
#print axioms stopLoss_spread_central_error
#print axioms density_of_strict_stopLoss_lower
end RiemannResearch.Analysis.HMHStrictStopLoss
