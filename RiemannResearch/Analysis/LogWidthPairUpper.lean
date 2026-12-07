import RiemannResearch.Analysis.LogWidthContourPairs
import RiemannResearch.Analysis.MontgomerySharpMesoscopicGap

/-!
# Bounds for the second factorial moment at 1/log T

Goldston, Lee, Schettler and Suriajaya, Part I, equation (6.1),
https://doi.org/10.1112/mtk.70127, provides the classical input
`GLSSPhysicalUnitTriangle`. Only its consequence at unfolded width two
is needed here. Their Part II, equation (1.12), also gives the unit-box
input directly, https://doi.org/10.1016/j.jnt.2026.05.010.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23 Asymptotics
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ContourWindowExclusion
open DyadicGapVarianceDuality DyadicPrimeGapZeroMode MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate
open DyadicAnchoredSinePairs (boxMean full cross mass block)

/-- Mean tent weight from pairs at different ordinates. For each u the
zero-radius box removes every distinct-label tie before integration. -/
def strictGapAverage (T r : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..r,
    actualIntervalMean T (-u) u - actualIntervalMean T 0 0) / r

theorem strictGapAverage_nonneg (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ strictGapAverage T r := by
  apply div_nonneg _ hr
  apply intervalIntegral.integral_nonneg hr
  intro u hu
  exact sub_nonneg.mpr (by simpa only [neg_zero] using closedCount_mono T hu.1)

/-- Exact splitting into coincident-ordinate and strictly positive distance contributions. -/
theorem triangle_per_radius_split (T : ℝ) {r : ℝ} (hr : 0 < r) :
    triangle T r / r = actualIntervalMean T 0 0 + strictGapAverage T r := by
  have hm : Monotone (fun u : ℝ => actualIntervalMean T (-u) u) :=
    fun _ _ h => closedCount_mono T h
  rw [strictGapAverage,
    intervalIntegral.integral_sub hm.intervalIntegrable intervalIntegrable_const,
    ← triangle_eq_box_integral T hr.le, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hr.ne'] <;> ring

private theorem moving_slope_iff_triangle {r : ℝ → ℝ}
    (hr : ∀ᶠ T in atTop, 0 < r T) (hw : ∀ᶠ T in atTop, r T / scale T ≤ 1) :
    Tendsto (fun T => movingPairSlope T (r T)) atTop (𝓝 0) ↔
      Tendsto (fun T => triangle T (r T) / r T) atTop (𝓝 0) := by
  let I := fun T : ℝ => ((ranks T).card : ℝ) / (T * scale T)
  have hi : Tendsto I atTop (𝓝 1) := contour_scale_intensity
  have he := endpoint_per_unfolded_width hr hw
  have hid : ∀ᶠ T in atTop, movingPairSlope T (r T) =
      I T * (triangle T (r T) / r T) + endpointTerm T (r T / scale T) / r T := by
    filter_upwards [hr, eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty]
      with T hp ht hn
    exact movingPairSlope_eq ht hp hn
  constructor
  · intro h
    have h0 := (h.sub he).div hi one_ne_zero
    simp only [sub_zero, zero_div] at h0
    apply h0.congr'
    filter_upwards [hid, hi.eventually_const_lt zero_lt_one] with T hT hp
    change (movingPairSlope T (r T) - endpointTerm T (r T / scale T) / r T) / I T = _
    rw [hT, add_sub_cancel_right, mul_div_cancel_left₀ _ hp.ne']
  · intro h
    have h0 := (hi.mul h).add he
    simp only [mul_zero, add_zero] at h0
    exact h0.congr' (hid.mono fun _ hT => hT.symm)

/-- At a prescribed radius, HMH controls exactly the tied part. The remaining
condition concerns positive distances at that same radius. -/
theorem moving_slope_iff_hmh_and_strict {r : ℝ → ℝ}
    (hr : ∀ᶠ T in atTop, 0 < r T) (hw : ∀ᶠ T in atTop, r T / scale T ≤ 1) :
    Tendsto (fun T => movingPairSlope T (r T)) atTop (𝓝 0) ↔
      ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ) ^ 2)
        ~[atTop] (fun T : ℝ => (Ncount 0 T : ℝ))) ∧
      Tendsto (fun T => strictGapAverage T (r T)) atTop (𝓝 0) := by
  constructor
  · intro h
    refine ⟨(hmh_and_density_of_moving_pairs hr hw h).1, ?_⟩
    apply squeeze_zero' (hr.mono fun T hp => strictGapAverage_nonneg T hp.le) _
      ((moving_slope_iff_triangle hr hw).mp h)
    filter_upwards [hr] with T hp
    rw [triangle_per_radius_split T hp]
    exact le_add_of_nonneg_left (by simpa only [neg_zero] using closedCount_nonneg T 0)
  · rintro ⟨hm, hs⟩
    have hj := (DyadicHMHContour.hmh_iff_signed_jump.mp hm).sub_const 1
    have hzero : Tendsto (fun T : ℝ => actualIntervalMean T 0 0) atTop (𝓝 0) := by
      rw [sub_self] at hj
      apply hj.congr'
      filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty] with T ht hn
      have h := actual_zeroMode_edge_split (l := 0) (r := 0) ht le_rfl hn
      simpa [smoothEdgeMean, anchorMean, selfWeight] using h.symm
    apply (moving_slope_iff_triangle hr hw).mpr
    have h0 := hzero.add hs
    rw [zero_add] at h0
    exact h0.congr' (hr.mono fun T hp => (triangle_per_radius_split T hp).symm)

/-- Only a fixed-width upper bound on the cumulative second moment is used. -/
theorem unit_box_le_second_moment {T : ℝ} (ht : 1 < T) :
    full T (1 / unfoldingScale T) / (T * unfoldingScale T) ≤ unfoldedWindowEnergy T 2 := by
  have hT := zero_lt_one.trans ht
  have hlog := Real.log_pos ht
  have hL := DyadicAnchoredSinePairs.scale_pos ht
  have hsec := (unfoldedWindowEnergy_secant_bounds ht zero_le_one (by norm_num : (1 : ℝ) < 2)).1
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hsec
  have hpos : 0 ≤ unfoldedWindowEnergy T 1 := by
    rw [unfoldedWindowEnergy, physicalTriangle_eq_collision_add_positive_gaps ht zero_le_one]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg zero_le_one (fun u _ => positiveGapMass_nonneg ht u)))
  rw [DyadicAnchoredSinePairs.cumulative_box_eq ht zero_le_one, add_div]
  have hu : T * unfoldingScale T = T * Real.log T / (2 * Real.pi) := (mul_div_assoc _ _ _).symm
  have he : 2 * (T * unfoldingScale T) * positiveGapMass T 1 / (T * unfoldingScale T) =
      2 * positiveGapMass T 1 := by field_simp [hT.ne', hL.ne']
  rw [he, hu]
  linarith only [hsec, hpos]

private theorem bounded_wider_moment (hG : GLSSPhysicalUnitTriangle) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T 2 ≤ B := by
  obtain ⟨A, hA, h⟩ := hG
  refine ⟨4 + Real.log 4 / Real.pi ^ 2 + A * (2 + Real.sqrt (Real.log 4)), by positivity, ?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop (2 * (2 * Real.pi))] with T hE hL
  have hL' : 2 ≤ Real.log T / (2 * Real.pi) := (le_div_iff₀ (by positivity)).2 hL
  have hu := (abs_le.mp (hE 2 (by norm_num) hL')).2
  norm_num only [show (2 : ℝ) + 2 = 4 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num] at hu
  have hfrac : 4 / (Real.log T / (2 * Real.pi)) ≤ (2 : ℝ) :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  linarith only [hu, mul_le_mul_of_nonneg_left (add_le_add_right hfrac (Real.sqrt (Real.log 4))) hA]

private theorem root_box_nonneg (S U : Finset ℂ) (w : ℝ) :
    0 ≤ DyadicAnchoredSinePairs.pairSum S U (DyadicAnchoredSinePairs.box w) := by
  unfold DyadicAnchoredSinePairs.pairSum DyadicAnchoredSinePairs.box
  apply Finset.sum_nonneg
  intro z _
  apply Finset.sum_nonneg
  intro y _
  split_ifs <;> positivity

private theorem scale_twice :
    ∀ᶠ T : ℝ in atTop, unfoldingScale (2 * T) ≤ 4 * scale T := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    scale_ratio_one.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)] with T ht hs
  have hT : 1 < T := by linarith
  have hL := DyadicAnchoredSinePairs.scale_pos hT
  have hx := (lt_div_iff₀ hL).mp hs
  have hdouble : unfoldingScale (2 * T) ≤ 2 * unfoldingScale T := by
    unfold unfoldingScale
    rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0), ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) ht]
  linarith only [hx, hdouble]

/-- The closed dyadic pair count, with tied partners, is bounded by the
full cumulative count of a single physical box. -/
theorem intensity_times_box_le_full {T r : ℝ} (ht : 2 * Real.pi < T)
    (hw : r * unfoldingScale (2 * T) ≤ scale T) (hm : 0 < mass (block T)) :
    ((ranks T).card : ℝ) / (T * scale T) * actualIntervalMean T (-r) r ≤
      full (2 * T) (1 / unfoldingScale (2 * T)) / (T * scale T) := by
  have ht' : 1 < T := by linarith [Real.pi_gt_three]
  have hT := zero_lt_one.trans ht'
  have hL := DyadicAnchoredSinePairs.scale_pos ht'
  have hL2 := DyadicAnchoredSinePairs.scale_pos (by linarith : 1 < 2 * T)
  have hs := scale_pos ht
  let w := 1 / unfoldingScale (2 * T)
  have hw0 : 0 ≤ w := (one_div_pos.mpr hL2).le
  have hR : r ≤ (unfoldingScale T * w) * (scale T / unfoldingScale T) := by
    rw [show (unfoldingScale T * w) * (scale T / unfoldingScale T) =
      scale T / unfoldingScale (2 * T) by dsimp [w]; field_simp [hL.ne', hL2.ne']]
    exact (le_div_iff₀ hL2).mpr hw
  have hb : actualIntervalMean T (-r) r ≤ boxMean T (unfoldingScale T * w) := by
    rw [boxMean_eq_rescaled ht (mul_nonneg hL.le hw0)]
    exact closedCount_mono T hR
  have hfull := DyadicAnchoredSinePairs.full_double ht' hw0 hm
  have hpos : 0 ≤ full T w := root_box_nonneg _ _ _
  have hcross : 0 ≤ cross T w := root_box_nonneg _ _ _
  have hcount : mass (block T) * actualIntervalMean T (-r) r ≤ full (2 * T) w := by
    linarith only [mul_le_mul_of_nonneg_left hb hm.le, hfull, hpos, hcross, hm]
  rw [blockCard_eq hT.le]
  calc
    _ = (mass (block T) * actualIntervalMean T (-r) r) / (T * scale T) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hcount (mul_nonneg hT.le hs.le)

/-- A bounded cumulative unit box is enough for an O(r) factorial-moment
estimate in the actual logarithmic windows. -/
theorem logWindow_slope_bounded_of_unit_box {B : ℝ} (hB : 0 ≤ B)
    (hbox : ∀ᶠ X : ℝ in atTop,
      full X (1 / unfoldingScale X) / (X * unfoldingScale X) ≤ B) :
    ∀ᶠ T : ℝ in atTop,
      0 ≤ movingPairSlope T (logRadius T) ∧ movingPairSlope T (logRadius T) ≤ 8 * B + 1 := by
  have double : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_atTop.mpr (fun b => (eventually_ge_atTop (b / 2)).mono fun _ ht => by linarith)
  have he := endpoint_per_unfolded_width logRadius_eventually_pos
    (logWindow_tendsto.eventually_le_const zero_lt_one)
  filter_upwards [double.eventually hbox, scale_twice, logRadius_eventually_pos,
    logRadius_tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_gt_atTop (2 * Real.pi), DyadicAnchoredSinePairs.block_mass_pos,
    eventually_anchor_nonempty, he.eventually_le_const zero_lt_one]
      with T hfull hs hr hq ht hm hn hend
  have hT : 0 < T := by linarith [Real.pi_gt_three]
  have hL := scale_pos ht
  have hu := DyadicAnchoredSinePairs.scale_pos (by linarith [Real.pi_gt_three] : 1 < 2 * T)
  have hw : logRadius T * unfoldingScale (2 * T) ≤ scale T := by
    linarith only [mul_le_mul_of_nonneg_right hq hu.le, hs]
  have hmul := intensity_times_box_le_full ht hw hm
  have hi : 0 ≤ ((ranks T).card : ℝ) / (T * scale T) := by positivity
  have htri : triangle T (logRadius T) / logRadius T ≤
      actualIntervalMean T (-(logRadius T)) (logRadius T) := by
    apply (div_le_iff₀ hr).mpr
    simpa only [mul_comm] using (triangle_box_sandwich T hr).2
  have hnum := (div_le_iff₀ (mul_pos (by linarith : 0 < 2 * T) hu)).mp hfull
  have hrat : full (2 * T) (1 / unfoldingScale (2 * T)) / (T * scale T) ≤ 8 * B := by
    apply (div_le_iff₀ (mul_pos hT hL)).mpr
    nlinarith only [hnum, mul_le_mul_of_nonneg_left hs (mul_nonneg hB (by linarith : 0 ≤ 2 * T))]
  refine ⟨movingPairSlope_nonneg hT.le hr.le, ?_⟩
  rw [movingPairSlope_eq ht hr hn]
  linarith only [mul_le_mul_of_nonneg_left htri hi, hmul, hrat, hend]

/-- The cumulative second moment at one fixed width is enough to control
all sufficiently high blocks at the prescribed shrinking width. -/
theorem logWindow_second_factorial_upper_of_width_two {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T 2 ≤ B) :
    ∀ᶠ T : ℝ in atTop,
      2 * dyadicCoefficient T (logWindow T) 2 ≤ (8 * B + 1) * logRadius T := by
  have hbox := hE.and (eventually_gt_atTop (1 : ℝ))
  have h := logWindow_slope_bounded_of_unit_box hB
    (hbox.mono fun X hX => (unit_box_le_second_moment hX.2).trans hX.1)
  filter_upwards [h, logRadius_eventually_pos] with T ht hr
  exact (div_le_iff₀ hr).mp ht.2

/-- GLSS Part I (6.1) is explicit in the type. Its fixed-width consequence
gives bounded normalized second factorial moments at r = 1/log T. -/
theorem logWindow_second_factorial_upper (hG : GLSSPhysicalUnitTriangle) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      2 * dyadicCoefficient T (logWindow T) 2 ≤ C * logRadius T := by
  obtain ⟨B, hB, hE⟩ := bounded_wider_moment hG
  exact ⟨8 * B + 1, by positivity, logWindow_second_factorial_upper_of_width_two hB hE⟩

/-- The unscaled physical factorial moment therefore tends to zero. -/
theorem logWindow_second_factorial_tendsto_zero (hG : GLSSPhysicalUnitTriangle) :
    Tendsto (fun T => 2 * dyadicCoefficient T (logWindow T) 2) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := logWindow_second_factorial_upper hG
  apply squeeze_zero' _ h
    (show Tendsto (fun T => C * logRadius T) atTop (𝓝 0) by
      simpa only [mul_zero] using logRadius_tendsto.const_mul C)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T ht
  unfold dyadicCoefficient
  exact mul_nonneg (by norm_num) (div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) ht)

#print axioms moving_slope_iff_hmh_and_strict
#print axioms logWindow_second_factorial_upper
end RiemannResearch.Analysis.ContourWindowExclusion
