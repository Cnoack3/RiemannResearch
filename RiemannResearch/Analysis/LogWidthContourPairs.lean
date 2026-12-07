import RiemannResearch.Analysis.MovingFactorialSimplicity

/-!
# The signed cutoff-two square at reciprocal logarithmic width

The physical window starts uniformly on [T,2T]. Its unfolded width is
1/log T. The change from the actual squared count to the square of the
unrounded signed contour keeps the full cross term and Euler-tail square.
The first moment supplies its unit diagonal coefficient.
For horizontal multiplicity and signed counting conventions see Goldston,
Lee, Schettler and Suriajaya, Part I, §§5–7, DOI 10.1112/mtk.70127.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23 Asymptotics
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ContourWindowExclusion
open DyadicGapVarianceDuality DyadicPrimeGapZeroMode PrimeCountingWindow
open OrdinateWindowVariance ActualZeroOrdinate ActualZeroCollisionCertificate

/-- Prescribed unfolded width. -/
def logRadius (T : ℝ) : ℝ := 1 / Real.log T

/-- Physical length of the prescribed window. -/
def logWindow (T : ℝ) : ℝ := logRadius T / scale T

theorem logRadius_tendsto : Tendsto logRadius atTop (𝓝 0) :=
  Real.tendsto_log_atTop.const_div_atTop 1

theorem logRadius_eventually_pos : ∀ᶠ T : ℝ in atTop, 0 < logRadius T :=
  (eventually_gt_atTop (1 : ℝ)).mono fun _ h => one_div_pos.mpr (Real.log_pos h)

theorem logWindow_tendsto : Tendsto logWindow atTop (𝓝 0) :=
  logRadius_tendsto.div_atTop scale_atTop

theorem logWindow_times_log_sq :
    Tendsto (fun T => logWindow T * (Real.log T) ^ 2) atTop (𝓝 (2 * Real.pi)) := by
  have h := scale_ratio_one.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h' := h.const_mul (2 * Real.pi)
  simp only [inv_one, mul_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T ht
  have hl := (Real.log_pos (by linarith [Real.pi_gt_three] : 1 < T)).ne'
  change (2 * Real.pi) * (scale T / (Real.log T / (2 * Real.pi)))⁻¹ =
    (1 / Real.log T / scale T) * (Real.log T) ^ 2
  field_simp [hl, (scale_pos ht).ne', Real.pi_ne_zero]

private theorem mean_integral (T h : ℝ) :
    (∫ v in Ioc (0 : ℝ) T, count T h v) = ∫ v, count T h v := by
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ Ioc (0 : ℝ) T <;> simp [count, hv]

private theorem count_integrals {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    IntegrableOn (count T h) (Ioc 0 T) volume ∧
    IntegrableOn (fun v => count T h v ^ 2) (Ioc 0 T) volume := by
  rw [show count T h = windowCount (labels T h) (coord T h) T h from
    funext (count_eq_window ht hh)]
  exact ⟨(windowCount_integrable _ _ _ _).integrableOn,
    (windowCount_sq_integrable _ _ _ _).integrableOn⟩

/-- The diagonal of the squared count is the observed first moment. -/
theorem square_count_eq {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    (∫ v in Ioc (0 : ℝ) T, count T h v ^ 2) / T =
      2 * dyadicCoefficient T h 2 + mean T h := by
  obtain ⟨hi, hi2⟩ := count_integrals ht hh
  have hf (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) T) :
      choices T h 2 v = (count T h v ^ 2 - count T h v) / 2 := by
    rw [choices_at_start hv, TranslatedSlitPairs.choose_two_cast]
    simp only [count, indicator_of_mem hv]
  rw [dyadicCoefficient, setIntegral_congr_fun measurableSet_Ioc hf,
    integral_div, integral_sub hi2 hi, mean_integral, mean]
  ring

/-- The full signed omitted term across the actual physical window. -/
def logWindowTail (T h v : ℝ) : ℝ :=
  (prefixCorrection 2 0 (2 * T - v + h)).re - (prefixCorrection 2 0 (2 * T - v)).re

private theorem tail_eq (T h v : ℝ) :
    logWindowTail T h v = (prefixCorrection 2 (2 * T - v) (2 * T - v + h)).re := by
  have e := congrArg Complex.re
    (prefixCorrection_add_adjacent (X := 2) (by decide) 0 (2 * T - v) (2 * T - v + h))
  simp only [Complex.add_re] at e
  unfold logWindowTail
  linarith

private theorem tail_continuous (T h : ℝ) : Continuous (logWindowTail T h) := by
  have hp := Complex.continuous_re.comp (prefixCorrection_continuous (X := 2) (by decide) 0)
  exact (hp.comp (by fun_prop : Continuous (fun v : ℝ => 2 * T - v + h))).sub
    (hp.comp (by fun_prop : Continuous (fun v : ℝ => 2 * T - v)))

theorem logWindowTail_bound (T : ℝ) {h : ℝ} (hh : 0 ≤ h) (v : ℝ) :
    |logWindowTail T h v| ≤ tailRate 2 * h := by
  rw [tail_eq]
  exact (Complex.abs_re_le_norm _).trans (by
    simpa only [add_sub_cancel_left, abs_of_nonneg hh] using
      prefixCorrection_length 2 (2 * T - v) (2 * T - v + h))

/-- The signed first-order Euler tail cancels in the interior of the whole
starting-height block. Only two strips of physical length h remain. -/
theorem integrated_logWindowTail (T h : ℝ) (ht : 0 ≤ T) :
    (∫ v in Ioc (0 : ℝ) T, logWindowTail T h v) =
      (∫ t in (2 * T)..(2 * T + h), (prefixCorrection 2 0 t).re) -
      (∫ t in T..(T + h), (prefixCorrection 2 0 t).re) := by
  let P := fun t : ℝ => (prefixCorrection 2 0 t).re
  have hc : Continuous P :=
    Complex.continuous_re.comp (prefixCorrection_continuous (X := 2) (by decide) 0)
  have hi (a b : ℝ) := hc.intervalIntegrable (μ := volume) a b
  have eqn (v : ℝ) : logWindowTail T h v = P (2 * T + h - v) - P (2 * T - v) := by
    unfold logWindowTail
    rw [show 2 * T + h - v = 2 * T - v + h by ring]
  rw [← intervalIntegral.integral_of_le ht]
  simp_rw [eqn]
  have hl : IntervalIntegrable (fun v : ℝ => P (2 * T + h - v)) volume 0 T :=
    (hc.comp (by fun_prop : Continuous (fun v : ℝ => 2 * T + h - v))).intervalIntegrable _ _
  have hr : IntervalIntegrable (fun v : ℝ => P (2 * T - v)) volume 0 T :=
    (hc.comp (by fun_prop : Continuous (fun v : ℝ => 2 * T - v))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hl hr,
    intervalIntegral.integral_comp_sub_left P (2 * T + h),
    intervalIntegral.integral_comp_sub_left P (2 * T)]
  rw [sub_zero, sub_zero, show 2 * T + h - T = T + h by ring, show 2 * T - T = T by ring]
  change (∫ t in (T + h)..(2 * T + h), P t) - (∫ t in T..(2 * T), P t) =
    (∫ t in (2 * T)..(2 * T + h), P t) - (∫ t in T..(T + h), P t)
  linarith only [intervalIntegral.integral_add_adjacent_intervals (hi T (T + h))
    (hi (T + h) (2 * T + h)),
    intervalIntegral.integral_add_adjacent_intervals (hi T (2 * T)) (hi (2 * T) (2 * T + h))]

/-- Cancellation improves the mean tail from O(h) to O(h/T). -/
theorem logWindowTail_mean_bound {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) :
    |(∫ v in Ioc (0 : ℝ) T, logWindowTail T h v) / T| ≤ h / (Real.pi * T) := by
  have strip (a : ℝ) :
      |∫ t in a..(a + h), (prefixCorrection 2 0 t).re| ≤ (1 / (Real.pi * 2)) * h := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => (prefixCorrection 2 0 t).re) (a := a) (b := a + h)
      (C := 1 / (Real.pi * 2)) (fun t _ => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans
          (by simpa using norm_prefixCorrection_le (X := 2) (by norm_num) 0 t))
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] using H
  rw [abs_div, abs_of_pos ht, integrated_logWindowTail _ _ ht.le]
  have hab (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hbnd := (hab _ _).trans (add_le_add (strip (2 * T)) (strip T))
  calc
    _ ≤ ((1 / (Real.pi * 2)) * h + (1 / (Real.pi * 2)) * h) / T :=
      div_le_div_of_nonneg_right hbnd ht.le
    _ = _ := by ring

/-- Mean of the unrounded signed contour in exactly the same physical windows. -/
def cutoffTwoWindowMean (T h : ℝ) : ℝ :=
  (∫ v in Ioc (0 : ℝ) T, reading (2 * T - v) (2 * T - v + h)) / T

theorem cutoffTwoWindowMean_exact {T h : ℝ} (ht : 1 ≤ T) (hh : 0 ≤ h) :
    cutoffTwoWindowMean T h = mean T h + (∫ v in Ioc (0 : ℝ) T, logWindowTail T h v) / T := by
  have hT := zero_le_one.trans ht
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    ((tail_continuous T h).intervalIntegrable (μ := volume) 0 T)
  have he (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) T) :
      reading (2 * T - v) (2 * T - v + h) = count T h v + logWindowTail T h v := by
    rw [reading_eq (by linarith [hv.2]) (by linarith), count, indicator_of_mem hv, tail_eq]
  rw [cutoffTwoWindowMean, setIntegral_congr_fun measurableSet_Ioc he,
    integral_add (count_integrals hT hh).1 hi, mean_integral, add_div, mean]

theorem cutoffTwoWindowMean_error {T h : ℝ} (ht : 1 ≤ T) (hh : 0 ≤ h) :
    |cutoffTwoWindowMean T h - mean T h| ≤ h / (Real.pi * T) := by
  rw [cutoffTwoWindowMean_exact ht hh, add_sub_cancel_left]
  exact logWindowTail_mean_bound (zero_lt_one.trans_le ht) hh

/-- Mean square of the unrounded physical signed contour with Euler cutoff two. -/
def cutoffTwoWindowSquare (T h : ℝ) : ℝ :=
  (∫ v in Ioc (0 : ℝ) T, reading (2 * T - v) (2 * T - v + h) ^ 2) / T

private def squareRemainder (T h v : ℝ) : ℝ :=
  2 * count T h v * logWindowTail T h v + logWindowTail T h v ^ 2

private theorem rem_bound {T h v : ℝ} (hh : 0 ≤ h) (hv : v ∈ Ioc (0 : ℝ) T) :
    |squareRemainder T h v| ≤ 2 * (tailRate 2 * h) * count T h v + (tailRate 2 * h) ^ 2 := by
  have hn : 0 ≤ count T h v := by simp [count, hv]
  have he := logWindowTail_bound T hh v
  unfold squareRemainder
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hn)]
    nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn)]
  · rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (logWindowTail T h v)]
    exact pow_le_pow_left₀ (abs_nonneg _) he 2

private theorem remainder_integrals {T h : ℝ} (ht : 0 ≤ T) (hh : 0 ≤ h) :
    IntegrableOn (squareRemainder T h) (Ioc 0 T) volume ∧
    IntegrableOn (fun v => 2 * (tailRate 2 * h) * count T h v + (tailRate 2 * h) ^ 2)
      (Ioc 0 T) volume := by
  have hmaj := ((count_integrals ht hh).1.const_mul (2 * (tailRate 2 * h))).add
    (integrableOn_const (s := Ioc (0 : ℝ) T) (C := (tailRate 2 * h) ^ 2)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  refine ⟨hmaj.mono' ?_ ?_, hmaj⟩
  · exact (((measurable_const.mul (measurable_dyadicCount ht hh)).mul
      (tail_continuous T h).measurable).add
        ((tail_continuous T h).measurable.pow_const 2)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))]
      with v hv
    simpa only [Real.norm_eq_abs, Pi.add_apply] using rem_bound hh hv

/-- Finite signed identity with the cross term and the square of the prime tail retained. -/
theorem cutoffTwoWindowSquare_exact {T h : ℝ} (ht : 1 ≤ T) (hh : 0 ≤ h) :
    cutoffTwoWindowSquare T h = 2 * dyadicCoefficient T h 2 + mean T h +
      (∫ v in Ioc (0 : ℝ) T,
        2 * count T h v * logWindowTail T h v + logWindowTail T h v ^ 2) / T := by
  have hT := zero_le_one.trans ht
  have he (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) T) :
      reading (2 * T - v) (2 * T - v + h) ^ 2 = count T h v ^ 2 + squareRemainder T h v := by
    rw [reading_eq (by linarith [hv.2]) (by linarith), count, indicator_of_mem hv,
      squareRemainder, count, indicator_of_mem hv, tail_eq]
    ring
  rw [cutoffTwoWindowSquare, setIntegral_congr_fun measurableSet_Ioc he,
    integral_add (count_integrals hT hh).2 (remainder_integrals hT hh).1, add_div,
    square_count_eq hT hh]
  rfl

/-- Deterministic error controlled by the first moment alone. -/
theorem cutoffTwoWindowSquare_error {T h : ℝ} (ht : 1 ≤ T) (hh : 0 ≤ h) :
    |cutoffTwoWindowSquare T h - (2 * dyadicCoefficient T h 2 + mean T h)| ≤
      2 * (tailRate 2 * h) * mean T h + (tailRate 2 * h) ^ 2 := by
  have hT : 0 < T := zero_lt_one.trans_le ht
  obtain ⟨ei, mi⟩ := remainder_integrals hT.le hh
  have hb : |∫ v in Ioc (0 : ℝ) T, squareRemainder T h v| ≤
      ∫ v in Ioc (0 : ℝ) T, 2 * (tailRate 2 * h) * count T h v + (tailRate 2 * h) ^ 2 := by
    refine (show |∫ v in Ioc (0 : ℝ) T, squareRemainder T h v| ≤
      ∫ v in Ioc (0 : ℝ) T, |squareRemainder T h v| by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) T))
            (squareRemainder T h))).trans ?_
    apply integral_mono_ae ei.abs mi
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))]
      with v hv
    exact rem_bound hh hv
  rw [integral_add ((count_integrals hT.le hh).1.const_mul _)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)),
    integral_const_mul, mean_integral, setIntegral_const, Real.volume_real_Ioc_of_le hT.le,
    sub_zero, smul_eq_mul] at hb
  rw [cutoffTwoWindowSquare_exact ht hh, add_sub_cancel_left, abs_div, abs_of_pos hT]
  apply (div_le_iff₀ hT).mpr
  change |∫ v in Ioc (0 : ℝ) T, squareRemainder T h v| ≤ _
  convert hb using 1
  unfold mean
  field_simp [hT.ne']

/-- Unit diagonal intensity at every eventually positive small physical width. -/
theorem mean_per_moving_radius {r : ℝ → ℝ} (hr : ∀ᶠ T in atTop, 0 < r T)
    (hw : ∀ᶠ T in atTop, r T / scale T ≤ 1) :
    Tendsto (fun T => mean T (r T / scale T) / r T) atTop (𝓝 1) := by
  obtain ⟨g, hg, hbound⟩ := mean_block_uniform_linear
  let I := fun T : ℝ => ((ranks T).card : ℝ) / (T * scale T)
  have hI : Tendsto I atTop (𝓝 1) := contour_scale_intensity
  have he : Tendsto (fun T => mean T (r T / scale T) / r T - I T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hg.div_atTop scale_atTop)
    filter_upwards [hr, hw, hbound, eventually_gt_atTop (2 * Real.pi)] with T hp hw' hb ht
    have hT : 0 < T := by linarith [Real.pi_gt_three]
    have hs := scale_pos ht
    have eqn : (mean T (r T / scale T) - r T / scale T * (Ncount T (2 * T) : ℝ) / T) / r T =
        mean T (r T / scale T) / r T - I T := by
      dsimp only [I]
      rw [← signedRanks_eq, ranks_card_eq hT.le]
      field_simp [hp.ne', hs.ne', hT.ne']
    rw [← eqn, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    calc
      _ ≤ (r T / scale T * g T) / r T :=
        div_le_div_of_nonneg_right (hb.2 _ (div_nonneg hp.le hs.le) hw') hp.le
      _ = _ := by field_simp [hp.ne', hs.ne']
  simpa only [sub_add_cancel, zero_add] using he.add hI

theorem logWindow_mean :
    Tendsto (fun T => mean T (logWindow T) / logRadius T) atTop (𝓝 1) :=
  mean_per_moving_radius logRadius_eventually_pos
    (logWindow_tendsto.eventually_le_const zero_lt_one)

/-- With no external short-interval estimate, the fraction of starts whose
cutoff-two binary test detects at least two labels is at most (1/2+o(1))r. -/
theorem logWindow_multiple_start_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop,
      (1 - excludedFraction 1 T (logWindow T)) / logRadius T ≤ 1 / 2 + ε := by
  filter_upwards [logRadius_eventually_pos, eventually_gt_atTop (2 * Real.pi),
    logWindow_mean.eventually_le_const (show 1 < 1 + 2 * ε by linarith)] with T hr ht hm
  have hT : 0 < T := by linarith [Real.pi_gt_three]
  have hh : 0 ≤ logWindow T := div_nonneg hr.le (scale_pos ht).le
  have he := excludedFraction_ge hT hh 1
  norm_num only [Nat.cast_one, one_add_one_eq_two] at he
  apply (div_le_iff₀ hr).mpr
  nlinarith only [he, (div_le_iff₀ hr).mp hm]

/-- After division by r the finite square error is O(h), hence O((log T)⁻²). -/
theorem logWindow_square_error_rate :
    ∀ᶠ T in atTop,
      |(cutoffTwoWindowSquare T (logWindow T) -
        (2 * dyadicCoefficient T (logWindow T) 2 + mean T (logWindow T))) / logRadius T| ≤
        (4 * tailRate 2 + (tailRate 2) ^ 2) * logWindow T := by
  filter_upwards [logRadius_eventually_pos, eventually_gt_atTop (2 * Real.pi),
    scale_atTop.eventually_ge_atTop 1,
    logWindow_mean.eventually_le_const (by norm_num : (1 : ℝ) < 2)]
    with T hp ht hs hm
  have hs' := scale_pos ht
  have hh : 0 ≤ logWindow T := div_nonneg hp.le hs'.le
  have hwr : logWindow T ≤ logRadius T := div_le_self hp.le hs
  have hm' := (div_le_iff₀ hp).mp hm
  have K := tailRate_nonneg 2
  rw [abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have H := cutoffTwoWindowSquare_error (by linarith [Real.pi_gt_three] : 1 ≤ T) hh
  refine H.trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hm'
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg K hh)),
    mul_le_mul_of_nonneg_left hwr (mul_nonneg (sq_nonneg (tailRate 2)) hh)]

/-- Keeping the sign of the linear Euler error gives the same physical-width
rate for the raw signed factorial moment. -/
theorem logWindow_signed_factorial_error :
    ∀ᶠ T in atTop,
      |(cutoffTwoWindowSquare T (logWindow T) - cutoffTwoWindowMean T (logWindow T)) /
          logRadius T - movingPairSlope T (logRadius T)| ≤
        (4 * tailRate 2 + (tailRate 2) ^ 2 + 1 / Real.pi) * logWindow T := by
  filter_upwards [logWindow_square_error_rate, logRadius_eventually_pos,
    eventually_gt_atTop (2 * Real.pi)] with T hs hr ht
  have hT : 1 < T := by linarith [Real.pi_gt_three]
  have hT0 := zero_lt_one.trans hT
  have hL := scale_pos ht
  have hh : 0 ≤ logWindow T := div_nonneg hr.le hL.le
  have hlog := Real.log_pos hT
  have htr : 1 / T ≤ logRadius T :=
    one_div_le_one_div_of_le hlog (by linarith only [Real.log_le_sub_one_of_pos hT0])
  have hmean : |(cutoffTwoWindowMean T (logWindow T) - mean T (logWindow T)) / logRadius T| ≤
      (1 / Real.pi) * logWindow T := by
    rw [abs_div, abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    refine (cutoffTwoWindowMean_error hT.le hh).trans ?_
    calc
      _ = ((1 / Real.pi) * logWindow T) * (1 / T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htr (mul_nonneg (by positivity) hh)
  let a := (cutoffTwoWindowSquare T (logWindow T) -
    (2 * dyadicCoefficient T (logWindow T) 2 + mean T (logWindow T))) / logRadius T
  let b := (cutoffTwoWindowMean T (logWindow T) - mean T (logWindow T)) / logRadius T
  have hab : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have hid : (cutoffTwoWindowSquare T (logWindow T) - cutoffTwoWindowMean T (logWindow T)) /
      logRadius T - movingPairSlope T (logRadius T) = a - b := by
    dsimp only [a, b, movingPairSlope, logWindow]
    ring
  rw [hid, add_mul]
  exact hab.trans (add_le_add hs hmean)

/-- The normalized raw signed square equals the ordered factorial slope plus 1+o(1). -/
theorem logWindow_square_sub_slope :
    Tendsto (fun T => cutoffTwoWindowSquare T (logWindow T) / logRadius T -
      movingPairSlope T (logRadius T)) atTop (𝓝 1) := by
  have he : Tendsto (fun T => (cutoffTwoWindowSquare T (logWindow T) -
      (2 * dyadicCoefficient T (logWindow T) 2 + mean T (logWindow T))) / logRadius T)
        atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto _ _ (𝓝 (0 : ℝ)) by
      simpa only [mul_zero] using logWindow_tendsto.const_mul (4 * tailRate 2 + (tailRate 2) ^ 2))
    simpa only [Real.norm_eq_abs] using logWindow_square_error_rate
  have hl := he.add logWindow_mean
  rw [zero_add] at hl
  apply hl.congr
  intro T
  change (_ - (2 * dyadicCoefficient T (logWindow T) 2 + mean T (logWindow T))) / logRadius T +
    mean T (logWindow T) / logRadius T =
    cutoffTwoWindowSquare T (logWindow T) / logRadius T -
      2 * dyadicCoefficient T (logWindow T) 2 / logRadius T
  ring

theorem movingPairSlope_nonneg {T r : ℝ} (ht : 0 ≤ T) (hr : 0 ≤ r) :
    0 ≤ movingPairSlope T r := by
  unfold movingPairSlope dyadicCoefficient
  exact div_nonneg (mul_nonneg (by norm_num) (div_nonneg
    (integral_nonneg (fun _ => Nat.cast_nonneg _)) ht)) hr

/-- The lower side of the target square asymptotic is unconditional. -/
theorem logWindow_square_lower {b : ℝ} (hb : b < 1) :
    ∀ᶠ T in atTop, b < cutoffTwoWindowSquare T (logWindow T) / logRadius T := by
  filter_upwards [logWindow_square_sub_slope.eventually_const_lt hb, logRadius_eventually_pos,
    eventually_ge_atTop (0 : ℝ)] with T h hr ht
  linarith only [h, movingPairSlope_nonneg ht hr.le]

/-- A sharp one-sided upper bound for an unrounded signed contour square is sufficient
and necessary for the ordered pair estimate at the prescribed logarithmic width. -/
theorem logWindow_slope_iff_square_upper :
    Tendsto (fun T => movingPairSlope T (logRadius T)) atTop (𝓝 0) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      cutoffTwoWindowSquare T (logWindow T) / logRadius T ≤ 1 + ε := by
  constructor
  · intro h ε hε
    have hl := logWindow_square_sub_slope.add h
    simp only [sub_add_cancel, add_zero] at hl
    exact hl.eventually_le_const (lt_add_of_pos_right 1 hε)
  · intro H
    apply tendsto_order.2
    constructor
    · intro b hb
      filter_upwards [logRadius_eventually_pos, eventually_ge_atTop (0 : ℝ)] with T hr ht
      exact hb.trans_le (movingPairSlope_nonneg ht hr.le)
    · intro b hb
      have he : 0 < b / 2 := half_pos hb
      filter_upwards [H (b / 2) he,
        logWindow_square_sub_slope.eventually_const_lt (show 1 - b / 2 < 1 by linarith)]
        with T hu hl
      linarith only [hu, hl, hb]

theorem hmh_and_density_of_logWindow_square_upper
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      cutoffTwoWindowSquare T (logWindow T) / logRadius T ≤ 1 + ε) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ) ^ 2)
      ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ))) ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) :=
  hmh_and_density_of_moving_pairs logRadius_eventually_pos
    (logWindow_tendsto.eventually_le_const zero_lt_one) (logWindow_slope_iff_square_upper.mpr h)

#print axioms logWindow_square_error_rate
#print axioms logWindow_slope_iff_square_upper
end RiemannResearch.Analysis.ContourWindowExclusion
