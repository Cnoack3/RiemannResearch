import RiemannResearch.Analysis.SignedPrimeSlitFourier
import RiemannResearch.Analysis.SinePalmFirstContourCoefficient
import RiemannResearch.Analysis.SineSlitCollision

/-!
# Strike differences for actual inclusive short gaps

The one-sided shortfall on the absolute distance between two distinct zero
labels includes all horizontal ties. The normalized integral of the translated
slit pair count computes this shortfall. Each closed interval of strikes
therefore bounds the empirical inclusive count by its finite difference.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate OrdinateCollisionCertificate MontgomeryPositiveGap
open SinePalmGapBlockSieve ActualZeroWindowVariance

/-- Per zero occurrence, the sum of the put payoffs on unordered pair distances. -/
def pairStopLoss (T h : ℝ) : ℝ := h * actualSlitPairMean T h

theorem firstUnfoldedCoeff_zeroStrike (T : ℝ) :
    firstUnfoldedCoeff T 0 = firstCoeffTieMass T := by
  classical
  have h : 2 * (∑ i ∈ Finset.range (Ncount 0 T),
      ((Ncount 0 (cutoffOrdinate T i) - (i+1) : ℕ) : ℝ)) =
      (occurrenceExcess (copyOrdinate T) : ℝ) := by
    exact_mod_cast firstCoeff_tied_prefix T
  rw [firstUnfoldedCoeff, zero_div, firstCoeff_eq_prefixCounts, firstCoeffTieMass, ← h]
  simp only [add_zero, min_eq_right (cutoffOrdinate_le T _)]
  by_cases hN : (Ncount 0 T : ℝ) = 0
  · simp [hN]
  · field_simp

private theorem firstCoeff_split {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    firstUnfoldedCoeff T q = firstCoeffTieMass T +
      (unfoldedCutoff T / (Ncount 0 T : ℝ)) * positiveGapMass T q := by
  rcases hq.eq_or_lt with rfl | hq
  · rw [firstUnfoldedCoeff_zeroStrike]
    have h : positiveGapMass T 0 = 0 := by
      classical
      have hz (d : ℝ) : (if 0 < d ∧ d ≤ 0 then (1 : ℝ) else 0) = 0 :=
        if_neg (by rintro ⟨h, h'⟩; linarith)
      change (∑ i : Copies T, ∑ j : Copies T,
        (if 0 < Real.log T / (2*Real.pi) * (copyOrdinate T j-copyOrdinate T i) ∧
          Real.log T / (2*Real.pi) * (copyOrdinate T j-copyOrdinate T i) ≤ 0
          then (1:ℝ) else 0)) / _ = _
      simp only [hz, Finset.sum_const_zero, zero_div]
    rw [h, mul_zero, add_zero]
  · exact firstCoeff_eq_ties_add_positiveGapMass hT hq

private theorem pairStopLoss_split {T h : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hh : 0 ≤ h) : pairStopLoss T h = h * firstCoeffTieMass T +
      (unfoldedCutoff T / (Ncount 0 T : ℝ)) * ∫ u in (0:ℝ)..h, positiveGapMass T u := by
  rcases hh.eq_or_lt with rfl | hh
  · simp [pairStopLoss]
  · rw [pairStopLoss, actualSlitPairMean_eq_ties_add_positive hT hN hh]
    unfold firstCoeffTieMass unfoldedCutoff
    have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    field_simp [hn, hh.ne', Real.pi_ne_zero] <;> ring

/-- The tie atom is the linear term in the difference of any two strikes. -/
theorem pairStopLoss_increment {T q h : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 ≤ q) (hqh : q ≤ h) :
    pairStopLoss T h - pairStopLoss T q = (h-q) * firstCoeffTieMass T +
      (unfoldedCutoff T / (Ncount 0 T : ℝ)) * ∫ u in q..h, positiveGapMass T u := by
  have hm := positiveGapMass_mono hT
  rw [pairStopLoss_split hT hN (hq.trans hqh), pairStopLoss_split hT hN hq,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hm.intervalIntegrable (a := 0) (b := q)) (hm.intervalIntegrable (a := q) (b := h))]
  ring

/-- A right secant retains the whole atom at zero and includes all pairs at q. -/
theorem firstCoeff_stopLoss_secant {T q h : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 ≤ q) (hqh : q < h) :
    firstUnfoldedCoeff T q ≤ (pairStopLoss T h - pairStopLoss T q)/(h-q) ∧
    (pairStopLoss T h - pairStopLoss T q)/(h-q) ≤ firstUnfoldedCoeff T h := by
  have hm := positiveGapMass_mono hT
  have ha := intervalIntegral.integral_mono_on (μ := volume) hqh.le
    (f := fun _ : ℝ => positiveGapMass T q) intervalIntegrable_const hm.intervalIntegrable
    (fun u hu => hm hu.1)
  have hb := intervalIntegral.integral_mono_on (μ := volume) hqh.le
    hm.intervalIntegrable (g := fun _ : ℝ => positiveGapMass T h) intervalIntegrable_const
    (fun u hu => hm hu.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at ha hb
  have hd : 0 ≤ unfoldedCutoff T / (Ncount 0 T : ℝ) :=
    div_nonneg (div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le)
      (by positivity)) (Nat.cast_nonneg _)
  rw [firstCoeff_split hT hq, firstCoeff_split hT (hq.trans hqh.le),
    pairStopLoss_increment hT hN hq hqh.le]
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hqh)).2
    nlinarith only [mul_le_mul_of_nonneg_left ha hd]
  · apply (div_le_iff₀ (sub_pos.mpr hqh)).2
    nlinarith only [mul_le_mul_of_nonneg_left hb hd]

private theorem pairStopLoss_nonnegative {T h : ℝ} (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hh : 0 < h) : 0 ≤ pairStopLoss T h := by
  apply mul_nonneg hh.le
  exact le_trans (by positivity) (tiedExcess_le_actualSlitPairMean hT hN hh)

/-- An actual upper comparison at the single strike 4q/3 gives a cubic model
term plus the signed comparison allowance divided by q/3. -/
theorem firstCoeff_le_of_stopLoss_comparison {T q ε : ℝ}
    (hT : 1 < T) (hN : 0 < Ncount 0 T) (hq : 0 < q)
    (hε : pairStopLoss T (4*q/3) ≤ SineSlitCollision.pairIntegral (4*q/3) + ε) :
    firstUnfoldedCoeff T q ≤ (64/243 : ℝ) * Real.pi^2 * q^3 + 3*ε/q := by
  have hqh : q < 4*q/3 := by linarith
  have hs := (firstCoeff_stopLoss_secant hT hN hq.le hqh).1
  have h0 := pairStopLoss_nonnegative hT hN hq
  have hm := SineSlitCollision.pairIntegral_le (le_trans hq.le hqh.le)
  apply hs.trans
  apply (div_le_iff₀ (sub_pos.mpr hqh)).2
  have he : ((64/243 : ℝ) * Real.pi^2 * q^3 + 3*ε/q)*(4*q/3-q) =
      Real.pi^2*(4*q/3)^4/36 + ε := by field_simp [hq.ne']; ring
  rw [he]
  linarith

/-- Density-one control of tied ordinates requires only an upper bound at
arbitrarily small fixed strikes for the pair stop-loss per unit strike. -/
theorem tieMass_tendsto_of_small_stopLoss
    (hoff : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧
      ∀ᶠ T : ℝ in atTop, pairStopLoss T h ≤ ε*h) :
    Tendsto firstCoeffTieMass atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun T => hb.trans_le (by unfold firstCoeffTieMass; positivity)
  · intro b hb
    obtain ⟨h, hh, hbound⟩ := hoff (b/2) (half_pos hb)
    filter_upwards [hbound, eventually_gt_atTop (1:ℝ), eventually_count_pos] with T hsmall hT hN
    have hs := (firstCoeff_stopLoss_secant hT hN (q := 0) le_rfl hh).1
    rw [firstUnfoldedCoeff_zeroStrike] at hs
    simp only [pairStopLoss, zero_mul, sub_zero] at hs
    have h1 := (le_div_iff₀ hh).mp hs
    change h * actualSlitPairMean T h ≤ b/2*h at hsmall
    exact lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans h1 hsmall) hh) (by linarith)


/-- Vanishing inclusive short-gap mass along dyadic widths is equivalent to
vanishing stop-loss per unit strike. In both directions the height threshold
can depend on the fixed strike. No sine-law comparison is required. -/
theorem dyadic_firstCoeff_small_iff_pairStopLoss_small :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      firstUnfoldedCoeff T ((1/2 : ℝ)^j) ≤ ε) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      pairStopLoss T ((1/2 : ℝ)^j) ≤ ε * ((1/2 : ℝ)^j)) := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with j hj
    filter_upwards [hj, eventually_gt_atTop (1:ℝ), eventually_count_pos] with T hH hT hN
    let q := (1/2 : ℝ)^j
    have hq : 0 < q := pow_pos (by norm_num) _
    have hzero : pairStopLoss T 0 = 0 := by simp [pairStopLoss]
    have hsec := (firstCoeff_stopLoss_secant hT hN (q := 0) le_rfl hq).2
    rw [hzero, sub_zero, sub_zero] at hsec
    exact (div_le_iff₀ hq).mp (hsec.trans hH)
  · intro h ε hε
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (h (ε/2) (half_pos hε))
    filter_upwards [eventually_ge_atTop (J+1)] with j hj
    cases j with
    | zero => omega
    | succ k =>
      have hk : J ≤ k := by omega
      filter_upwards [hJ k hk, eventually_gt_atTop (1:ℝ), eventually_count_pos] with T hF hT hN
      let q := (1/2 : ℝ)^k
      have hq : 0 < q := pow_pos (by norm_num) _
      have hh : 0 < q*(1/2 : ℝ) := by positivity
      have hlt : q*(1/2 : ℝ) < q := by linarith
      rw [pow_succ]
      apply ((firstCoeff_stopLoss_secant hT hN hh.le hlt).1).trans
      apply (div_le_iff₀ (sub_pos.mpr hlt)).2
      calc
        pairStopLoss T q - pairStopLoss T (q*(1/2 : ℝ)) ≤ pairStopLoss T q :=
          sub_le_self _ (pairStopLoss_nonnegative hT hN hh)
        _ ≤ (ε/2)*q := hF
        _ = ε * (q - q*(1/2 : ℝ)) := by ring

end RiemannResearch.Analysis.PrimeCountingWindow
