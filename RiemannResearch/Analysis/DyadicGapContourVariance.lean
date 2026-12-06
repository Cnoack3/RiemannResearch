import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.DyadicPrimeGapHorizontalLimit
import RiemannResearch.Analysis.TruncatedPrimeCountingWindow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The horizontal contour contribution to the actual dyadic variance

Integrate the signed cutoff-two identity in the unfolded radius. The Euler
remainder is bounded by its length before integration. The clipping estimate
is uniform over both offsets. These estimates isolate the full ordinary
variance at fixed width up to an additive error tending to zero. No estimate
for the average of the horizontal arguments is assumed in these comparisons.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open DyadicPrimeGapZeroMode PrimeCountingWindow MontgomeryPrimeTrace

/-- Integral of the unrounded signed cutoff-two rectangle. -/
def cutoffTwoTriangle (T r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, truncatedIntervalMean 2 T (-u) u

/-- This integral includes the one-sided jumps at the two endpoints.
It has no self-label subtraction. -/
def horizontalTriangle (T r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, horizontalMean T (-u) u

/-- Integrated smooth primitive with the same clipped dyadic offsets. -/
def smoothTriangle (T r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, smoothEdgeMean T (-u) u

theorem triangle_eq_box_integral (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    triangle T r = ∫ u in (0 : ℝ)..r, actualIntervalMean T (-u) u := by
  rw [triangle_eq_integrated_counts, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hr]
  simpa only [sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := r)
      (fun u => actualIntervalMean T (-u) u) r

private theorem box_int (T a b : ℝ) :
    IntervalIntegrable (fun u => actualIntervalMean T (-u) u) volume a b := by
  have hm : Monotone (fun u => actualIntervalMean T (-u) u) := fun _ _ h => closedCount_mono T h
  exact hm.intervalIntegrable

private theorem cont_smooth (T : ℝ) : Continuous (fun u => smoothEdgeMean T (-u) u) := by
  have hb : Continuous bandBulkPrimitive :=
    continuous_iff_continuousAt.mpr fun u => (bandBulkPrimitive_deriv u).continuousAt
  unfold smoothEdgeMean anchorMean clip
  fun_prop

private theorem cont_tail (T : ℝ) : Continuous (fun u => cutoffTwoTail T (-u) u) := by
  have hp := prefixCorrection_continuous (X := 2) (by norm_num) (0 : ℝ)
  have he (a b : ℝ) : prefixCorrection 2 a b = prefixCorrection 2 0 b - prefixCorrection 2 0 a := by
    have h := prefixCorrection_add_adjacent (X := 2) (by norm_num) 0 a b
    rw [← h]
    abel
  have eqf : (fun u => cutoffTwoTail T (-u) u) = fun u =>
      anchorMean T (fun x => (prefixCorrection 2 0 (clip T (x + u / scale T)) -
        prefixCorrection 2 0 (clip T (x + -u / scale T))).re) := by
    funext u
    unfold cutoffTwoTail
    apply congrArg (anchorMean T)
    funext x
    rw [he (clip T (x + -u / scale T)) (clip T (x + u / scale T))]
  rw [eqf]
  have point (x : ℝ) : Continuous (fun u : ℝ =>
      (prefixCorrection 2 0 (clip T (x + u / scale T)) -
       prefixCorrection 2 0 (clip T (x + -u / scale T))).re) := by
    have h₁ : Continuous (fun u : ℝ => clip T (x + u / scale T)) := by unfold clip; fun_prop
    have h₂ : Continuous (fun u : ℝ => clip T (x + -u / scale T)) := by unfold clip; fun_prop
    exact Complex.continuous_re.comp ((hp.comp h₁).sub (hp.comp h₂))
  unfold anchorMean
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact point _

private theorem integral_linear_error {r k : ℝ} {f : ℝ → ℝ} (hr : 0 ≤ r)
    (hf : IntervalIntegrable f volume 0 r) (h : ∀ u ∈ Icc 0 r, |f u| ≤ (2 * k) * u) :
    |∫ u in (0 : ℝ)..r, f u| ≤ k * r ^ 2 := by
  have hl : Continuous (fun u : ℝ => (2 * k) * u) := by fun_prop
  calc
    _ ≤ ∫ u in (0 : ℝ)..r, |f u| := intervalIntegral.abs_integral_le_integral_abs hr
    _ ≤ ∫ u in (0 : ℝ)..r, (2 * k) * u :=
      intervalIntegral.integral_mono_on hr hf.abs (hl.intervalIntegrable _ _) h
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- Finite signed equality. The omitted right-edge correction is added to
the actual triangle when forming the raw cutoff-two integral. -/
theorem cutoffTwoTriangle_eq {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r)
    (hn : (signedRanks T).Nonempty) :
    cutoffTwoTriangle T r = triangle T r + ∫ u in (0 : ℝ)..r, cutoffTwoTail T (-u) u := by
  rw [triangle_eq_box_integral T hr, ← intervalIntegral.integral_add (box_int T 0 r)
    ((cont_tail T).intervalIntegrable 0 r)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hr] at hu
  have hl : -u ≤ u := by linarith [hu.1]
  change truncatedIntervalMean 2 T (-u) u = actualIntervalMean T (-u) u + cutoffTwoTail T (-u) u
  rw [cutoffTwo_edge_split ht hl hn, actual_zeroMode_edge_split ht hl hn]

/-- Uniform finite quadratic-in-radius estimate for the integrated Euler tail.
The bound holds for every positive radius at the very same height. -/
theorem cutoffTwoTriangle_error {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r)
    (hn : (signedRanks T).Nonempty) :
    |cutoffTwoTriangle T r - triangle T r| ≤ (tailRate 2 / scale T) * r ^ 2 := by
  rw [cutoffTwoTriangle_eq ht hr hn, add_sub_cancel_left]
  apply integral_linear_error hr ((cont_tail T).intervalIntegrable _ _)
  intro u hu
  have hl : -u ≤ u := by linarith [hu.1]
  have he : truncatedIntervalMean 2 T (-u) u - actualIntervalMean T (-u) u =
      cutoffTwoTail T (-u) u := by
    rw [cutoffTwo_edge_split ht hl hn, actual_zeroMode_edge_split ht hl hn]
    ring
  rw [← he]
  exact (truncatedIntervalMean_error (X := 2) (by norm_num) ht hl).trans_eq (by ring)

/-- The smooth term and the self-label subtraction are both explicit in the
finite triangular identity. -/
theorem triangle_eq_horizontal_add_smooth {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r)
    (hn : (signedRanks T).Nonempty) :
    triangle T r = horizontalTriangle T r + smoothTriangle T r - r := by
  have he : horizontalTriangle T r = ∫ u in (0 : ℝ)..r,
      ((actualIntervalMean T (-u) u - smoothEdgeMean T (-u) u) + 1) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hr] at hu
    have hl : -u ≤ u := by linarith [hu.1]
    change horizontalMean T (-u) u = actualIntervalMean T (-u) u - smoothEdgeMean T (-u) u + 1
    rw [actual_zeroMode_edge_split ht hl hn]
    simp only [selfWeight, if_pos (show -u ≤ 0 ∧ 0 ≤ u from ⟨neg_nonpos.mpr hu.1,hu.1⟩)]
    ring
  have ha := box_int T 0 r
  have hs : IntervalIntegrable (fun u => smoothEdgeMean T (-u) u) volume 0 r :=
    (cont_smooth T).intervalIntegrable 0 r
  rw [intervalIntegral.integral_add (ha.sub hs) intervalIntegrable_const,
    intervalIntegral.integral_sub ha hs, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, ← triangle_eq_box_integral T hr] at he
  change horizontalTriangle T r = triangle T r - smoothTriangle T r + r at he
  linarith only [he]

/-- One large-height threshold controls every symmetric radius through one
physical unit. Integrating the main width 2u gives exactly r squared. -/
theorem smoothTriangle_error_uniform :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ scale T →
      |smoothTriangle T r - r ^ 2| ≤ (K / scale T + C / T) * r ^ 2 := by
  obtain ⟨K, hK, hsm⟩ := smoothEdgeMean_error
  obtain ⟨C, hC, hclip⟩ := scaledWidthMean_loss_uniform
  refine ⟨K, C, hK, hC, ?_⟩
  filter_upwards [hclip, eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty]
    with T h ht hn
  intro r hr hR
  have hL := scale_pos ht
  have hlin : Continuous (fun u : ℝ => 2 * u) := by fun_prop
  have hi : (∫ u in (0 : ℝ)..r, 2 * u) = r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hed : smoothTriangle T r - r ^ 2 =
      ∫ u in (0 : ℝ)..r, smoothEdgeMean T (-u) u - 2 * u := by
    rw [intervalIntegral.integral_sub ((cont_smooth T).intervalIntegrable _ _)
      (hlin.intervalIntegrable _ _), hi]
    rfl
  rw [hed]
  apply integral_linear_error hr (((cont_smooth T).sub hlin).intervalIntegrable 0 r)
  intro u hu
  have hl : -u ≤ u := by linarith [hu.1]
  have hw := hu.2.trans hR
  have hc := h hl ((le_div_iff₀ hL).mpr (by linarith) : -1 ≤ -u / scale T)
    ((div_le_iff₀ hL).mpr (by linarith) : u / scale T ≤ 1)
  have hs := hsm ht hl hn
  have he := abs_sub_le (smoothEdgeMean T (-u) u) (anchorMean T (scaledWidth T (-u) u)) (2 * u)
  have ht' : |anchorMean T (scaledWidth T (-u) u) - 2 * u| ≤ (u - -u) * (C / T) := by
    rw [abs_of_nonpos (by linarith [hc.1])]
    linarith [hc.2]
  calc
    _ ≤ K * ((u - -u) / scale T) + (u - -u) * (C / T) := he.trans (add_le_add hs ht')
    _ = _ := by ring

theorem fixedWidth_smoothTriangle {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => smoothTriangle T r) atTop (𝓝 (r ^ 2)) := by
  obtain ⟨K, C, _, _, h⟩ := smoothTriangle_error_uniform
  have hb := ((scale_atTop.const_div_atTop K).add
    ((tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop).const_div_atTop C)).mul_const (r ^ 2)
  have he : Tendsto (fun T => smoothTriangle T r - r ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [add_zero,zero_mul] using hb)
    filter_upwards [h, scale_atTop.eventually_ge_atTop r] with T ht hR
    simpa only [Real.norm_eq_abs, id_eq] using ht r hr hR
  have hlim := he.add_const (r ^ 2)
  rw [zero_add] at hlim
  apply hlim.congr
  intro T
  change smoothTriangle T r - r ^ 2 + r ^ 2 = smoothTriangle T r
  ring

theorem variance_eq_scaled_triangle {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r)
    (hn : (signedRanks T).Nonempty) :
    variance T (r / scale T) = ((ranks T).card : ℝ) / (T * scale T) * triangle T r +
      mean T (r / scale T) - (mean T (r / scale T)) ^ 2 + endpointTerm T (r / scale T) := by
  rw [← varianceTriangle_eq ht hr]
  have ht0 : T ≠ 0 := by linarith [Real.pi_gt_three]
  have hs := (scale_pos ht).ne'
  have hne : (ranks T).Nonempty := signedRanks_eq T ▸ hn
  have hc : ((ranks T).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
  unfold varianceTriangle
  field_simp [ht0,hs,hc]
  <;> ring

/-- The variance differs by o(1) from the horizontal integral with the
actual intensity factor. This absolute error estimate does not assume that
the horizontal integral is bounded. -/
theorem variance_sub_horizontal_tendsto {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => variance T (r / scale T) -
      (((ranks T).card : ℝ) / (T * scale T)) * horizontalTriangle T r) atTop (𝓝 0) := by
  have hm := fixedWidth_mean hr
  have he := fixedWidth_endpoint hr
  have hs := fixedWidth_smoothTriangle hr
  have h := (((contour_scale_intensity.mul (hs.sub_const r)).add hm).sub (hm.pow 2)).add he
  rw [show (1 : ℝ) * (r ^ 2 - r) + r - r ^ 2 + 0 = 0 by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty] with T ht hn
  have ht0 : T ≠ 0 := by linarith [Real.pi_gt_three]
  have hL := (scale_pos ht).ne'
  have hcard : ((ranks T).card : ℝ) ≠ 0 := by
    have hne : (ranks T).Nonempty := signedRanks_eq T ▸ hn
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  have eq1 := (varianceTriangle_eq ht hr).trans (triangle_eq_horizontal_add_smooth ht hr hn)
  unfold varianceTriangle at eq1
  change ((ranks T).card : ℝ) / (T * scale T) * (smoothTriangle T r - r) +
    mean T (r / scale T) - (mean T (r / scale T)) ^ 2 + endpointTerm T (r / scale T) =
    variance T (r / scale T) - ((ranks T).card : ℝ) / (T * scale T) * horizontalTriangle T r
  field_simp [ht0, hL, hcard] at eq1 ⊢
  linarith only [eq1]

/-- The absolute error between the variance and the normalized horizontal
integral, divided by the unfolded width, tends to zero uniformly through any
fixed bounded range of positive widths. This includes arbitrarily small
radii at a given height. It gives no upper estimate on the horizontal term. -/
theorem variance_horizontal_uniform_relative {R e : ℝ} (hR : 0 < R) (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 < r → r ≤ R →
      |variance T (r / scale T) -
        ((ranks T).card : ℝ) / (T * scale T) * horizontalTriangle T r| ≤ e * r := by
  let δ := min 1 (e / (12 * (R + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hbudget := (le_div_iff₀ (show 0 < 12 * (R + 1) by positivity)).mp
    (min_le_right (1 : ℝ) (e / (12 * (R + 1))))
  change δ * (12 * (R + 1)) ≤ e at hbudget
  obtain ⟨g,hg,hmean⟩ := mean_block_uniform_linear
  obtain ⟨f,hf,hend⟩ := endpointTerm_uniform_linear
  obtain ⟨K,C,_,_,hsmooth⟩ := smoothTriangle_error_uniform
  have hsrate : Tendsto (fun T => K / scale T + C / T) atTop (𝓝 0) := by
    have hh : Tendsto (fun T : ℝ => C / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using (scale_atTop.const_div_atTop K).add hh
  filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty,
    scale_atTop.eventually_ge_atTop (max 1 R), hmean, hend, hsmooth,
    hg.eventually_lt_const hδ, hf.eventually_lt_const hδ, hsrate.eventually_lt_const hδ,
    (Metric.tendsto_nhds.mp contour_scale_intensity) δ hδ]
    with T ht hn hL hm hE hs hg' hf' hK hd
  intro r hr hrR
  let d := ((ranks T).card : ℝ) / (T * scale T)
  let w := r / scale T
  let q := mean T w / r
  have hd0 : |d - 1| ≤ δ := by simpa only [Real.dist_eq] using hd.le
  have hL1 : 1 ≤ scale T := (le_max_left _ _).trans hL
  have hRL : r ≤ scale T := hrR.trans ((le_max_right _ _).trans hL)
  have hw0 : 0 ≤ w := div_nonneg hr.le (scale_pos ht).le
  have hw1 : w ≤ 1 := (div_le_one (scale_pos ht)).mpr hRL
  have hwr : w ≤ r := div_le_self hr.le hL1
  have wt (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ δ) : w * a ≤ r * δ :=
    (mul_le_mul_of_nonneg_right hwr ha).trans (mul_le_mul_of_nonneg_left hu hr.le)
  have hEnd := (hE.2 _ hw0 hw1).trans (wt _ hE.1 hf'.le)
  have hM := (hm.2 _ hw0 hw1).trans (wt _ hm.1 hg'.le)
  have hcenter : w * (Ncount T (2 * T) : ℝ) / T = r * d := by
    dsimp [w,d]
    rw [← signedRanks_eq, ranks_card_eq (show 0 ≤ T by linarith [Real.pi_gt_three])]
    ring
  have hqr : r * q = mean T w := by dsimp [q]; field_simp [hr.ne']
  rw [hcenter, ← hqr, ← mul_sub, abs_mul, abs_of_pos hr] at hM
  have hq := (mul_le_mul_iff_of_pos_left hr).mp hM
  have hq1 : |q - 1| ≤ 2 * δ := (abs_sub_le q d 1).trans (by linarith only [hq,hd0])
  have hq4 : |q + 1| ≤ 4 := by
    have h := abs_le.mp hq1
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have hds : |d - q ^ 2| ≤ 9 * δ := by
    have hau : |1 - q ^ 2| ≤ 8 * δ := by
      rw [abs_sub_comm,show q ^ 2 - 1 = (q - 1) * (q + 1) by ring,abs_mul]
      calc
        _ ≤ (2 * δ) * 4 := mul_le_mul hq1 hq4 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    exact (abs_sub_le d 1 (q ^ 2)).trans (by linarith only [hd0,hau])
  have hd2 : |d| ≤ 2 := by
    have h := abs_le.mp hd0
    exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have hS := (hs r hr.le hRL).trans (mul_le_mul_of_nonneg_right hK.le (sq_nonneg r))
  have heq : variance T w - d * horizontalTriangle T r =
      d * (smoothTriangle T r - r ^ 2) + r * (q - d) +
      r ^ 2 * (d - q ^ 2) + endpointTerm T w := by
    rw [variance_eq_scaled_triangle ht hr.le hn, triangle_eq_horizontal_add_smooth ht hr.le hn]
    change d * (horizontalTriangle T r + smoothTriangle T r - r) +
      mean T w - (mean T w) ^ 2 + endpointTerm T w - d * horizontalTriangle T r = _
    rw [← hqr]
    ring
  change |variance T w - d * horizontalTriangle T r| ≤ e * r
  rw [heq]
  calc
    _ ≤ (|d * (smoothTriangle T r - r ^ 2)| + |r * (q - d)|) +
        |r ^ 2 * (d - q ^ 2)| + |endpointTerm T w| := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 2 * (δ * r ^ 2) + r * δ + r ^ 2 * (9 * δ) + r * δ := by
      simp only [abs_mul,abs_of_pos hr,abs_of_nonneg (sq_nonneg r)]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul hd2 hS (abs_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_left hq hr.le))
        (mul_le_mul_of_nonneg_left hds (sq_nonneg r))) hEnd
    _ = r * (11 * r * δ + 2 * δ) := by ring
    _ ≤ r * e := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      nlinarith only [hbudget,mul_le_mul_of_nonneg_right hrR hδ.le,mul_nonneg hR.le hδ.le,hδ.le]
    _ = _ := mul_comm _ _

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.variance_horizontal_uniform_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms variance_horizontal_uniform_relative

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.cutoffTwoTriangle_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoffTwoTriangle_error

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.smoothTriangle_error_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothTriangle_error_uniform

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.variance_sub_horizontal_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms variance_sub_horizontal_tendsto

end RiemannResearch.Analysis.DyadicGapVarianceDuality
