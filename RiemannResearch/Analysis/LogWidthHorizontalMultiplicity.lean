import RiemannResearch.Analysis.LogWidthPairUpper
import RiemannResearch.Analysis.GLSSHorizontalThirdMoment
import RiemannResearch.Analysis.HMHStrictStopLoss

/-!
# Horizontal multiplicity in the logarithmic cutoff-two square

At unfolded width 1/log T, subtract the observed tent mass of ordered pairs
at distinct ordinates, with its dyadic intensity. The remaining square measures
the increment of the cumulative horizontal collision excess. The finite
identity retains the physical endpoints, the first moment and both Euler-tail terms.

The horizontal multiplicity convention and its simplicity consequence are from
Goldston, Lee, Schettler and Suriajaya, Part I, §7, doi:10.1112/mtk.70127.
The prime-two criterion uses the previously formalized implication from one
translated third moment. Its literature input comes from Arias de Reyna and
Rodgers, Corollary 35, https://arxiv.org/abs/2311.13441.
-/

noncomputable section
open Filter Set MeasureTheory Asymptotics Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ContourWindowExclusion

open DyadicGapVarianceDuality DyadicPrimeGapZeroMode OrdinateWindowVariance
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open GLSSPrimeTwoBand GLSSHorizontalThirdMoment

local notation "HMH" =>
  ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ) ^ 2)
    ~[atTop] (fun T => (Ncount 0 T : ℝ)))

/-- Occurrences per unit unfolded length in the actual dyadic block. -/
def logWindowBlockIntensity (T : ℝ) : ℝ := ((ranks T).card : ℝ) / (T * scale T)

/-- Subtract only pairs with distinct ordinates. A tied partner keeps its full weight. -/
def correctedLogWindowSquare (T : ℝ) : ℝ :=
  cutoffTwoWindowSquare T (logWindow T) / logRadius T -
    logWindowBlockIntensity T * strictGapAverage T (logRadius T)

/-- The sharp one-sided bound for the corrected signed square. -/
def CorrectedLogWindowUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, correctedLogWindowSquare T ≤ 1 + ε

private theorem logWindow_slope_split {T : ℝ} (ht : 2 * Real.pi < T)
    (hr : 0 < logRadius T) (hn : (signedRanks T).Nonempty) :
    movingPairSlope T (logRadius T) =
      logWindowBlockIntensity T * (actualIntervalMean T 0 0 + strictGapAverage T (logRadius T)) +
        endpointTerm T (logWindow T) / logRadius T := by
  rw [movingPairSlope_eq ht hr hn, triangle_per_radius_split T hr]
  rfl

/-- Exact physical square after removing the positive-gap tent. The last
integral contains the signed linear cross term and the Euler-tail square. -/
theorem correctedLogWindowSquare_exact {T : ℝ} (ht : 2 * Real.pi < T)
    (hr : 0 < logRadius T) (hn : (signedRanks T).Nonempty) :
    correctedLogWindowSquare T =
      logWindowBlockIntensity T * actualIntervalMean T 0 0 + mean T (logWindow T) / logRadius T +
        endpointTerm T (logWindow T) / logRadius T +
        (∫ v in Ioc (0 : ℝ) T, 2 * count T (logWindow T) v * logWindowTail T (logWindow T) v +
          logWindowTail T (logWindow T) v ^ 2) / T / logRadius T := by
  have h := logWindow_slope_split ht hr hn
  change 2 * dyadicCoefficient T (logWindow T) 2 / logRadius T = _ at h
  rw [correctedLogWindowSquare, cutoffTwoWindowSquare_exact (h := logWindow T)
    (by linarith [Real.pi_gt_three] : 1 ≤ T) (div_nonneg hr.le (scale_pos ht).le)]
  linear_combination h

private theorem logWindow_singleton_jump :
    ∀ᶠ T : ℝ in atTop, actualIntervalMean T 0 0 = horizontalMean T 0 0 - 1 := by
  filter_upwards [eventually_gt_atTop (2 * Real.pi), DyadicHMHContour.eventually_ties_eq_horizontal]
    with T ht hj
  have he : DyadicAnchoredSinePairs.tieMean T = actualIntervalMean T 0 0 := by
    simpa only [DyadicAnchoredSinePairs.boxMean_zero, zero_mul, neg_zero] using
      (boxMean_eq_rescaled (q := 0) ht le_rfl)
  exact he.symm.trans hj

private theorem logWindow_tie_nonneg :
    ∀ᶠ T : ℝ in atTop, 0 ≤ logWindowBlockIntensity T * actualIntervalMean T 0 0 := by
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T ht
  have hp : 0 < T := by linarith [Real.pi_gt_three]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hp (scale_pos ht)).le)
    (by simpa only [neg_zero] using closedCount_nonneg T 0)

/-- The dyadic tied-pair numerator is the increment of the cumulative excess. -/
theorem logWindow_tie_excess_exact :
    ∀ᶠ T : ℝ in atTop,
      (logWindowBlockIntensity T * actualIntervalMean T 0 0) * (T * scale T) =
        (occurrenceExcess (copyOrdinate (2 * T)) : ℝ) - occurrenceExcess (copyOrdinate T) := by
  filter_upwards [eventually_gt_atTop (2 * Real.pi), logWindow_singleton_jump,
    DyadicHMHContour.eventually_jump_difference] with T ht hj he
  have hp : 0 < T := by linarith [Real.pi_gt_three]
  rw [logWindowBlockIntensity, blockCard_eq hp.le, hj, ← he]
  field_simp [hp.ne', (scale_pos ht).ne']

/-- No moment estimate is needed for the unit diagonal after the observed
strict-gap mass and the observed tie mass have both been accounted for. -/
theorem correctedLogWindowSquare_sub_ties :
    Tendsto (fun T => correctedLogWindowSquare T -
      logWindowBlockIntensity T * actualIntervalMean T 0 0) atTop (𝓝 1) := by
  have he : Tendsto (fun T => endpointTerm T (logWindow T) / logRadius T) atTop (𝓝 0) :=
    endpoint_per_unfolded_width logRadius_eventually_pos
      (logWindow_tendsto.eventually_le_const zero_lt_one)
  have h := logWindow_square_sub_slope.add he
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2 * Real.pi), logRadius_eventually_pos,
    eventually_anchor_nonempty] with T ht hr hn
  dsimp only [correctedLogWindowSquare]
  linear_combination -(logWindow_slope_split ht hr hn)

/-- The corrected square recovers the normalized dyadic horizontal collision excess. -/
theorem correctedLogWindowSquare_sub_excess :
    Tendsto (fun T => correctedLogWindowSquare T -
      ((occurrenceExcess (copyOrdinate (2 * T)) : ℝ) - occurrenceExcess (copyOrdinate T)) /
        (T * scale T)) atTop (𝓝 1) := by
  apply correctedLogWindowSquare_sub_ties.congr'
  filter_upwards [eventually_gt_atTop (2 * Real.pi), logWindow_tie_excess_exact] with T ht he
  have hp : 0 < T := by linarith [Real.pi_gt_three]
  rw [← he, mul_div_cancel_right₀ _ (mul_pos hp (scale_pos ht)).ne']

/-- Before replacing the first moment by its limit or dropping endpoints,
the error in recovering the dyadic collision excess is O(1/(log T)^2). -/
theorem correctedLogWindowSquare_excess_error :
    ∀ᶠ T : ℝ in atTop,
      |correctedLogWindowSquare T - mean T (logWindow T) / logRadius T -
        endpointTerm T (logWindow T) / logRadius T -
        ((occurrenceExcess (copyOrdinate (2 * T)) : ℝ) - occurrenceExcess (copyOrdinate T)) /
          (T * scale T)| ≤ (4 * tailRate 2 + (tailRate 2) ^ 2) * logWindow T := by
  filter_upwards [eventually_gt_atTop (2 * Real.pi), logRadius_eventually_pos,
    eventually_anchor_nonempty, logWindow_tie_excess_exact, logWindow_square_error_rate]
      with T ht hr hn he hb
  have hp : 0 < T := by linarith [Real.pi_gt_three]
  have h := logWindow_slope_split ht hr hn
  change 2 * dyadicCoefficient T (logWindow T) 2 / logRadius T = _ at h
  rw [← he, mul_div_cancel_right₀ _ (mul_pos hp (scale_pos ht)).ne', correctedLogWindowSquare]
  have hid :
      cutoffTwoWindowSquare T (logWindow T) / logRadius T -
        logWindowBlockIntensity T * strictGapAverage T (logRadius T) -
        mean T (logWindow T) / logRadius T - endpointTerm T (logWindow T) / logRadius T -
        logWindowBlockIntensity T * actualIntervalMean T 0 0 =
      (cutoffTwoWindowSquare T (logWindow T) -
        (2 * dyadicCoefficient T (logWindow T) 2 + mean T (logWindow T))) / logRadius T := by
    linear_combination h
  rwa [hid]

/-- Finite prime-two majorant for exactly the tied-pair contribution to the
corrected square. The score can use any positive Fourier cutoff. -/
theorem logWindow_ties_prime_two_upper :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, 0 < H →
      ((logWindowBlockIntensity T * actualIntervalMean T 0 0) * (T * scale T)) ^ 2 ≤
        fullScore (2 * T) H * horizontalThird (2 * T) := by
  filter_upwards [eventually_gt_atTop (2 * Real.pi), logWindow_tie_excess_exact,
    logWindow_tie_nonneg] with T ht he hz
  intro H hH
  have hp : 0 < T := by linarith [Real.pi_gt_three]
  have hu : (logWindowBlockIntensity T * actualIntervalMean T 0 0) * (T * scale T) ≤
      (occurrenceExcess (copyOrdinate (2 * T)) : ℝ) := by
    rw [he]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hc : 0 ≤ horizontalThird (2 * T) :=
    Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
  exact (pow_le_pow_left₀ (mul_nonneg hz (mul_pos hp (scale_pos ht)).le) hu 2).trans
    ((excess_sq_le_ties_mul_third (2 * T)).trans
      (mul_le_mul_of_nonneg_right (ties_le_fullScore (2 * T) hH) hc))

/-- A prime-two upper bound directly on the corrected contour, uniform in
the finite Fourier cutoff. The third moment appears at the same upper height. -/
theorem correctedLogWindowSquare_prime_two_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ H : ℕ, 0 < H →
      correctedLogWindowSquare T ≤ 1 + ε +
        Real.sqrt (fullScore (2 * T) H * horizontalThird (2 * T)) / (T * scale T) := by
  filter_upwards [eventually_gt_atTop (2 * Real.pi), logWindow_ties_prime_two_upper,
    correctedLogWindowSquare_sub_ties.eventually_le_const (lt_add_of_pos_right 1 hε)]
      with T ht hmode hdiag
  intro H hH
  have hp : 0 < T := by linarith [Real.pi_gt_three]
  have hbound : logWindowBlockIntensity T * actualIntervalMean T 0 0 ≤
      Real.sqrt (fullScore (2 * T) H * horizontalThird (2 * T)) / (T * scale T) := by
    apply (le_div_iff₀ (mul_pos hp (scale_pos ht))).mpr
    exact Real.le_sqrt_of_sq_le (hmode H hH)
  linarith only [hdiag, hbound]

theorem correctedLogWindowSquare_eventually_gt {b : ℝ} (hb : b < 1) :
    ∀ᶠ T : ℝ in atTop, b < correctedLogWindowSquare T := by
  filter_upwards [correctedLogWindowSquare_sub_ties.eventually_const_lt hb, logWindow_tie_nonneg]
    with T hT hp
  linarith only [hT, hp]

/-- The corrected square tends to one exactly under HMH, at the prescribed
radius and with no premise about strictly positive gaps. -/
theorem hmh_iff_correctedLogWindow_limit :
    HMH ↔ Tendsto correctedLogWindowSquare atTop (𝓝 1) := by
  have hi : Tendsto logWindowBlockIntensity atTop (𝓝 1) := contour_scale_intensity
  constructor
  · intro hm
    have hj := (DyadicHMHContour.hmh_iff_signed_jump.mp hm).sub_const 1
    rw [sub_self] at hj
    have ha : Tendsto (fun T => actualIntervalMean T 0 0) atTop (𝓝 0) :=
      hj.congr' (logWindow_singleton_jump.mono fun _ hT => hT.symm)
    simpa only [mul_zero, add_zero, sub_add_cancel] using
      correctedLogWindowSquare_sub_ties.add (hi.mul ha)
  · intro h
    have hd := h.sub correctedLogWindowSquare_sub_ties
    rw [sub_self] at hd
    have hv : Tendsto (fun T => logWindowBlockIntensity T * actualIntervalMean T 0 0)
        atTop (𝓝 0) := by
      apply hd.congr
      intro T
      ring
    have hdiv := hv.div hi one_ne_zero
    rw [zero_div] at hdiv
    have ha : Tendsto (fun T => actualIntervalMean T 0 0) atTop (𝓝 0) := by
      apply hdiv.congr'
      filter_upwards [hi.eventually_const_lt zero_lt_one] with T hT
      exact mul_div_cancel_left₀ _ hT.ne'
    apply DyadicHMHContour.hmh_iff_signed_jump.mpr
    have h1 := ha.add_const 1
    rw [zero_add] at h1
    exact h1.congr' (logWindow_singleton_jump.mono fun _ hT => by linarith only [hT])

theorem hmh_iff_correctedLogWindow_upper : HMH ↔ CorrectedLogWindowUpper := by
  rw [hmh_iff_correctedLogWindow_limit]
  constructor
  · intro h ε hε
    exact h.eventually_le_const (lt_add_of_pos_right 1 hε)
  · intro h
    apply tendsto_order.mpr
    refine ⟨fun _ ha => correctedLogWindowSquare_eventually_gt ha, ?_⟩
    intro b hb
    filter_upwards [h ((b - 1) / 2) (by linarith)] with T hT
    linarith

theorem glss_counts_iff_correctedLogWindow_upper :
    GLSSCountAsymptotics ↔ CorrectedLogWindowUpper :=
  (Iff.intro (fun h : GLSSCountAsymptotics => h.horizontal)
    glss_counts_of_horizontal_multiplicity).trans hmh_iff_correctedLogWindow_upper

/-- The microscopic corrected square and the cumulative corrected GLSS central
bin have the same sharp one-sided criterion. -/
theorem correctedLogWindow_upper_iff_central_bin :
    CorrectedLogWindowUpper ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      GLSSAlternative.correctedCentralBin T ≤ 1 + ε :=
  glss_counts_iff_correctedLogWindow_upper.symm.trans
    GLSSAlternative.glss_counts_iff_correctedCentralBin_upper

theorem correctedLogWindow_upper_iff_strict_stopLoss
    (hw : MontgomeryPositiveGap.ShortWindowSecondMomentUpper) :
    CorrectedLogWindowUpper ↔ HMHStrictStopLoss.StrictStopLossLower :=
  hmh_iff_correctedLogWindow_upper.symm.trans (HMHStrictStopLoss.hmh_iff_strict_stopLoss_lower hw)

/-- The earlier third-moment criterion tests the corrected square with the
prime-two modes of original consecutive edges retained in the band. -/
theorem correctedLogWindow_upper_iff_prime_two
    (hw : MicroscopicRankCover.BoundedRankWindowMoment (1 / Real.pi) 1)
    (g : ℝ → ℝ) (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    CorrectedLogWindowUpper ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
      bandScore T (g T) H / (Ncount 0 T : ℝ) < ε :=
  glss_counts_iff_correctedLogWindow_upper.symm.trans
    (glss_counts_iff_bandScore_of_thirdWindow hw g hg)

/-- Recover the original uncorrected target exactly by adding smallness of
the strictly positive gaps at the same logarithmic radius. -/
theorem logWindow_square_upper_iff_corrected_and_strict :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      cutoffTwoWindowSquare T (logWindow T) / logRadius T ≤ 1 + ε) ↔
    CorrectedLogWindowUpper ∧ Tendsto (fun T => strictGapAverage T (logRadius T)) atTop (𝓝 0) :=
  logWindow_slope_iff_square_upper.symm.trans
    ((moving_slope_iff_hmh_and_strict logRadius_eventually_pos
      (logWindow_tendsto.eventually_le_const zero_lt_one)).trans
        (and_congr hmh_iff_correctedLogWindow_upper Iff.rfl))

/-- The original sharp square needs exactly the earlier prime-two condition
and decay of the distinct-ordinate tent at the prescribed radius. -/
theorem logWindow_square_upper_iff_prime_two_and_strict
    (hw : MicroscopicRankCover.BoundedRankWindowMoment (1 / Real.pi) 1)
    (g : ℝ → ℝ) (hg : ∀ᶠ T : ℝ in atTop, 0 ≤ g T) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      cutoffTwoWindowSquare T (logWindow T) / logRadius T ≤ 1 + ε) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∃ H : ℕ, 0 < H ∧
      bandScore T (g T) H / (Ncount 0 T : ℝ) < ε) ∧
      Tendsto (fun T => strictGapAverage T (logRadius T)) atTop (𝓝 0) :=
  logWindow_square_upper_iff_corrected_and_strict.trans
    (and_congr (correctedLogWindow_upper_iff_prime_two hw g hg) Iff.rfl)

theorem simple_critical_density_of_correctedLogWindow_upper (h : CorrectedLogWindowUpper) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) := by
  have hj := (DyadicHMHContour.hmh_iff_signed_jump.mp
    (hmh_iff_correctedLogWindow_upper.mpr h)).sub_const 1
  rw [sub_self] at hj
  apply DyadicAnchoredSinePairs.simpleCritical_of_dyadic_ties
  exact hj.congr' (DyadicHMHContour.eventually_ties_eq_horizontal.mono fun _ he => he.symm)

#print axioms correctedLogWindowSquare_sub_excess
#print axioms hmh_iff_correctedLogWindow_upper
#print axioms correctedLogWindow_upper_iff_prime_two

end RiemannResearch.Analysis.ContourWindowExclusion
