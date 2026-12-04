import RiemannResearch.Analysis.MicroscopicPairStopLoss
import RiemannResearch.Analysis.GLSSZeroCounts

/-!
# Horizontal multiplicity and microscopic stop-loss

The atom of tied pairs contributes exactly a linear function of strike to the
empirical pair stop-loss. The horizontal multiplicity hypothesis therefore
removes its normalized contribution uniformly over positive strikes. The
remaining dyadic condition concerns strictly positive distances.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23 Asymptotics
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPositiveGap SinePalmGapBlockSieve ActualZeroWindowVariance

local notation "HMH" =>
  ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
    ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ)))

/-- Per zero occurrence, the shortfall from pairs of strictly positive distance. -/
def strictPairStopLoss (T q : ℝ) : ℝ :=
  (unfoldedCutoff T / (Ncount 0 T : ℝ)) * ∫ u in (0:ℝ)..q, positiveGapMass T u

/-- Tied pairs contribute the full strike, including at strike zero. -/
theorem pairStopLoss_sub_strict_eq {T q : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 ≤ q) :
    pairStopLoss T q - strictPairStopLoss T q = q * firstCoeffTieMass T := by
  have h := pairStopLoss_increment hT hN (q := 0) le_rfl hq
  have hz : pairStopLoss T 0 = 0 := by simp [pairStopLoss]
  rw [hz, sub_zero, sub_zero] at h
  unfold strictPairStopLoss
  linarith

/-- Normalizing by any positive strike leaves exactly the same tied-pair mass. -/
theorem pairStopLoss_sub_strict_div {T q : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 < q) :
    (pairStopLoss T q - strictPairStopLoss T q)/q = firstCoeffTieMass T := by
  rw [pairStopLoss_sub_strict_eq hT hN hq.le]
  field_simp [hq.ne']

/-- The GLSS horizontal multiplicity hypothesis controls unordered ties per occurrence. -/
theorem horizontalMultiplicity_iff_firstCoeffTieMass :
    HMH ↔ Tendsto firstCoeffTieMass atTop (𝓝 0) := by
  rw [horizontalMultiplicity_iff_excess_ratio]
  have hfun (T : ℝ) : firstCoeffTieMass T =
      ((occurrenceExcess (copyOrdinate T) : ℝ)/(Ncount 0 T : ℝ))/2 := by
    simp [firstCoeffTieMass, div_eq_mul_inv]
    ring
  constructor
  · intro h
    simpa only [← hfun, zero_div] using h.div_const (2:ℝ)
  · intro h
    have htimes (T : ℝ) : firstCoeffTieMass T * 2 =
        (occurrenceExcess (copyOrdinate T) : ℝ)/(Ncount 0 T : ℝ) := by
      rw [hfun]
      ring
    simpa only [htimes, zero_mul] using h.mul_const (2:ℝ)

/-- A positive strike may depend arbitrarily on height. Its normalized tie
contribution tends to zero exactly under the horizontal multiplicity hypothesis. -/
theorem horizontalMultiplicity_iff_moving_stopLoss (q : ℝ → ℝ)
    (hq : ∀ᶠ T in atTop, 0 < q T) :
    HMH ↔ Tendsto (fun T => (pairStopLoss T (q T) - strictPairStopLoss T (q T))/q T)
      atTop (𝓝 0) := by
  rw [horizontalMultiplicity_iff_firstCoeffTieMass]
  apply tendsto_congr'
  filter_upwards [hq, eventually_gt_atTop (1:ℝ), eventually_count_pos] with T hq' hT hN
  exact (pairStopLoss_sub_strict_div hT hN hq').symm

/-- One height threshold controls the normalized tie error at every positive strike. -/
theorem uniform_normalized_stopLoss_ties_of_hmh (h : HMH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q →
      |(pairStopLoss T q - strictPairStopLoss T q)/q| < ε := by
  have ht := (horizontalMultiplicity_iff_firstCoeffTieMass.mp h).eventually_lt_const hε
  filter_upwards [ht, eventually_gt_atTop (1:ℝ), eventually_count_pos] with T ht hT hN
  intro q hq
  have hn : 0 ≤ firstCoeffTieMass T := by unfold firstCoeffTieMass; positivity
  rwa [pairStopLoss_sub_strict_div hT hN hq, abs_of_nonneg hn]

/-- Under HMH, small positive-gap stop-loss per strike is necessary and sufficient
for vanishing of the actual inclusive short-gap count along dyadic strikes. -/
theorem dyadic_firstCoeff_small_iff_strictPairStopLoss_small_of_hmh (hm : HMH) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      firstUnfoldedCoeff T ((1/2 : ℝ)^j) ≤ ε) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      strictPairStopLoss T ((1/2 : ℝ)^j) ≤ ε * ((1/2 : ℝ)^j)) := by
  rw [dyadic_firstCoeff_small_iff_pairStopLoss_small]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with j hj
    filter_upwards [hj, eventually_gt_atTop (1:ℝ), eventually_count_pos] with T hf hT hN
    let q := (1/2 : ℝ)^j
    have hq : 0 < q := pow_pos (by norm_num) _
    have hn : 0 ≤ firstCoeffTieMass T := by unfold firstCoeffTieMass; positivity
    change pairStopLoss T q ≤ ε*q at hf
    change strictPairStopLoss T q ≤ ε*q
    linarith only [hf, pairStopLoss_sub_strict_eq hT hN hq.le, mul_nonneg hq.le hn]
  · intro h ε hε
    have ht := (horizontalMultiplicity_iff_firstCoeffTieMass.mp hm).eventually_lt_const
      (half_pos hε)
    filter_upwards [h (ε/2) (half_pos hε)] with j hj
    filter_upwards [hj, ht, eventually_gt_atTop (1:ℝ), eventually_count_pos] with T hf ht hT hN
    let q := (1/2 : ℝ)^j
    have hq : 0 < q := pow_pos (by norm_num) _
    change strictPairStopLoss T q ≤ (ε/2)*q at hf
    change pairStopLoss T q ≤ ε*q
    nlinarith only [hf, pairStopLoss_sub_strict_eq hT hN hq.le, mul_le_mul_of_nonneg_left ht.le hq.le]

/-- The same reduction can be applied directly to the strictly positive pair
count normalized per zero occurrence. -/
theorem dyadic_firstCoeff_small_iff_positiveGapPerOccurrence_small_of_hmh (hm : HMH) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      firstUnfoldedCoeff T ((1/2 : ℝ)^j) ≤ ε) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      unfoldedCutoff T / (Ncount 0 T : ℝ) * positiveGapMass T ((1/2 : ℝ)^j) ≤ ε) := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with j hj
    filter_upwards [hj, eventually_gt_atTop (1:ℝ)] with T hf hT
    have hq : 0 < (1/2 : ℝ)^j := pow_pos (by norm_num) _
    have he := firstCoeff_eq_ties_add_positiveGapMass hT hq
    have hn : 0 ≤ firstCoeffTieMass T := by unfold firstCoeffTieMass; positivity
    change firstUnfoldedCoeff T _ = firstCoeffTieMass T + _ at he
    linarith
  · intro h ε hε
    have ht := (horizontalMultiplicity_iff_firstCoeffTieMass.mp hm).eventually_lt_const
      (half_pos hε)
    filter_upwards [h (ε/2) (half_pos hε)] with j hj
    filter_upwards [hj, ht, eventually_gt_atTop (1:ℝ)] with T hf ht hT
    have hq : 0 < (1/2 : ℝ)^j := pow_pos (by norm_num) _
    have he := firstCoeff_eq_ties_add_positiveGapMass hT hq
    change firstUnfoldedCoeff T _ = firstCoeffTieMass T + _ at he
    linarith

/-- The inclusive dyadic criterion separates exactly into horizontal multiplicity
and the residual contribution of strictly positive pair distances. -/
theorem dyadic_firstCoeff_small_iff_hmh_and_strictPairStopLoss_small :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      firstUnfoldedCoeff T ((1/2 : ℝ)^j) ≤ ε) ↔
    HMH ∧ (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      strictPairStopLoss T ((1/2 : ℝ)^j) ≤ ε * ((1/2 : ℝ)^j)) := by
  constructor
  · intro h
    have hF := dyadic_firstCoeff_small_iff_pairStopLoss_small.mp h
    have hm : HMH := by
      apply horizontalMultiplicity_iff_firstCoeffTieMass.mpr
      apply tieMass_tendsto_of_small_stopLoss
      intro ε hε
      obtain ⟨j, hj⟩ := (hF ε hε).exists
      exact ⟨(1/2 : ℝ)^j, pow_pos (by norm_num) _, hj⟩
    exact ⟨hm, (dyadic_firstCoeff_small_iff_strictPairStopLoss_small_of_hmh hm).mp h⟩
  · rintro ⟨hm, hs⟩
    exact (dyadic_firstCoeff_small_iff_strictPairStopLoss_small_of_hmh hm).mpr hs

end RiemannResearch.Analysis.PrimeCountingWindow
