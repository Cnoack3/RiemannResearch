import RiemannResearch.Analysis.DyadicGapContourVariance
import RiemannResearch.Analysis.DyadicVariancePCC
import RiemannResearch.Analysis.DyadicGapHeightMultiplicity
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The sparse fixed-width variance bound and the signed horizontal edge

The finite secants pass between a triangular average and a closed box at
half the width. The two occurrence labels are different and may have equal
height. The resulting small-box property is the dyadic version of essential
simplicity discussed in Goldston, Lee, Schettler and Suriajaya,
https://arxiv.org/abs/2507.06823, (ES1) and (ES2). Their hypotheses are
not used here. The actual small-window horizontal bound remains open.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open DyadicPrimeGapZeroMode ActualZeroCollisionCertificate

/-- The requested pointwise-in-width upper bound for the actual variance.
The width is chosen before the height threshold. -/
def SparseVarianceUpper : Prop :=
  ∀ c : ℝ, 0 < c → ∃ r : ℝ, 0 < r ∧ ∀ᶠ T : ℝ in atTop,
    variance T (r / scale T) ≤ r - r ^ 2 + c * r

/-- Existence of one fixed positive radius with small window mass for every
tolerance. In each occurrence below the exact statistic is specified. -/
def SmallFixedBoxes (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ r : ℝ, 0 < r ∧ ∀ᶠ T : ℝ in atTop, F T r ≤ c

/-- The normalized tent is sandwiched by the closed box at its radius and
half of the closed box at half its radius. -/
theorem triangle_box_sandwich (T : ℝ) {r : ℝ} (hr : 0 < r) :
    (r / 2) * actualIntervalMean T (-(r / 2)) (r / 2) ≤ triangle T r ∧
    triangle T r ≤ r * actualIntervalMean T (-r) r := by
  have hh := half_pos hr
  have lo := (le_div_iff₀ hh).mp (triangle_secants T (r / 2) hh).2
  rw [add_halves] at lo
  have hz := triangle_mono T hh.le
  rw [triangle_zero] at hz
  have hi := (div_le_iff₀ hr).mp (triangle_secants T r hr).1
  rw [sub_self, triangle_zero, sub_zero] at hi
  constructor <;> nlinarith only [lo,hz,hi]

/-- A finite enclosure directly in terms of the signed cutoff-two values.
No smoothness or sine assumption is required, including at tied ordinates. -/
theorem cutoffTwo_box_sandwich {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 < r) :
    (r / 2) * (truncatedIntervalMean 2 T (-(r / 2)) (r / 2) -
      tailRate 2 * (r / scale T)) ≤ triangle T r ∧
    triangle T r ≤ r * (truncatedIntervalMean 2 T (-r) r +
      tailRate 2 * (2 * r / scale T)) := by
  obtain ⟨lo,hi⟩ := triangle_box_sandwich T hr
  have h₁ := truncatedIntervalMean_error (X := 2) (by norm_num) ht
    (show -(r / 2) ≤ r / 2 by linarith)
  have h₂ := truncatedIntervalMean_error (X := 2) (by norm_num) ht
    (show -r ≤ r by linarith)
  rw [show r / 2 - -(r / 2) = r by ring, abs_le] at h₁
  rw [show r - -r = 2 * r by ring,abs_le] at h₂
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith [h₁.2]) (half_pos hr).le).trans lo,
    hi.trans (mul_le_mul_of_nonneg_left (by linarith [h₂.1]) hr.le)⟩

/-- A lower obstruction already forced by the one-sided jump at zero. The
horizontal jump equals the normalized squared height multiplicity, including
all occurrences with the same ordinate. -/
theorem variance_ge_horizontalJump {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 < r)
    (hn : (signedRanks T).Nonempty) :
    ((ranks T).card : ℝ) / (T * scale T) * (r * (horizontalMean T 0 0 - 1)) +
      mean T (r / scale T) - (mean T (r / scale T)) ^ 2 + endpointTerm T (r / scale T) ≤
      variance T (r / scale T) := by
  have hz := actual_zeroMode_edge_split (l := 0) (r := 0) ht le_rfl hn
  simp [smoothEdgeMean,anchorMean,selfWeight] at hz
  have hj := (le_div_iff₀ hr).mp (equalHeight_le_triangle T hr)
  have hb : r * (horizontalMean T 0 0 - 1) ≤ triangle T r := by
    rw [← hz, mul_comm]
    exact hj
  have hp : 0 ≤ ((ranks T).card : ℝ) / (T * scale T) :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith [Real.pi_gt_three]) (scale_pos ht).le)
  rw [variance_eq_scaled_triangle ht hr.le hn]
  linarith only [mul_le_mul_of_nonneg_left hb hp]

private theorem triangle_upper_of_variance {r b e : ℝ} (hr : 0 < r) (he : 0 < e)
    (h : ∀ᶠ T : ℝ in atTop, variance T (r / scale T) ≤ b) :
    ∀ᶠ T : ℝ in atTop, triangle T r ≤ b + r ^ 2 - r + e := by
  have hm := fixedWidth_mean hr.le
  have h1 := contour_scale_intensity.inv₀ one_ne_zero
  have hc : Tendsto (fun _ : ℝ => b) atTop (𝓝 b) := tendsto_const_nhds
  have hl := h1.mul (((hc.add (hm.pow 2)).sub hm).sub (fixedWidth_endpoint hr.le))
  simp only [inv_one,one_mul,sub_zero] at hl
  filter_upwards [h,hl.eventually_lt_const (lt_add_of_pos_right (b + r ^ 2 - r) he),
    eventually_gt_atTop (2 * Real.pi)] with T hv hu ht
  apply le_trans _ hu.le
  rw [← varianceTriangle_eq ht hr.le]
  change varianceTriangle T r ≤ (((ranks T).card : ℝ) / (T * scale T))⁻¹ *
    (b + (mean T (r / scale T)) ^ 2 - mean T (r / scale T) - endpointTerm T (r / scale T))
  rw [inv_div]
  have hp : 0 ≤ T * scale T / ((ranks T).card : ℝ) :=
    div_nonneg (mul_nonneg (by linarith [Real.pi_gt_three]) (scale_pos ht).le) (Nat.cast_nonneg _)
  calc
    _ = T * scale T / ((ranks T).card : ℝ) *
        (variance T (r / scale T) + (mean T (r / scale T)) ^ 2 - mean T (r / scale T) -
          endpointTerm T (r / scale T)) := by unfold varianceTriangle; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hv]) hp

private theorem variance_upper_of_triangle {r b e : ℝ} (hr : 0 < r) (he : 0 < e)
    (h : ∀ᶠ T : ℝ in atTop, triangle T r ≤ b) :
    ∀ᶠ T : ℝ in atTop, variance T (r / scale T) ≤ b + r - r ^ 2 + e := by
  have hm := fixedWidth_mean hr.le
  have hl := ((((contour_scale_intensity.mul_const b).add hm).sub (hm.pow 2)).add
    (fixedWidth_endpoint hr.le))
  simp only [one_mul,add_zero] at hl
  filter_upwards [h,hl.eventually_lt_const (lt_add_of_pos_right (b + r - r ^ 2) he),
    eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty] with T htri hu ht hn
  rw [variance_eq_scaled_triangle ht hr.le hn]
  have hp : 0 ≤ ((ranks T).card : ℝ) / (T * scale T) := by
    apply div_nonneg (Nat.cast_nonneg _)
    exact mul_nonneg (by linarith [Real.pi_gt_three]) (scale_pos ht).le
  change ((ranks T).card : ℝ) / (T * scale T) * b + mean T (r / scale T) -
    (mean T (r / scale T)) ^ 2 + endpointTerm T (r / scale T) < _ at hu
  linarith only [hu, mul_le_mul_of_nonneg_left htri hp]

theorem sparseVarianceUpper_iff_closed_boxes :
    SparseVarianceUpper ↔ SmallFixedBoxes (fun T r => actualIntervalMean T (-r) r) := by
  constructor
  · intro h c hc
    obtain ⟨r,hr,hv⟩ := h (c / 8) (by positivity)
    have hp := triangle_upper_of_variance hr (show 0 < (c / 8) * r by positivity) hv
    refine ⟨r / 2,half_pos hr,?_⟩
    filter_upwards [hp] with T ht
    apply (mul_le_mul_iff_of_pos_left (half_pos hr)).mp
    nlinarith only [ht,(triangle_box_sandwich T hr).1,mul_nonneg hc.le hr.le]
  · intro h c hc
    obtain ⟨r,hr,hb⟩ := h (c / 2) (half_pos hc)
    have he : ∀ᶠ T : ℝ in atTop, triangle T r ≤ r * (c / 2) := by
      filter_upwards [hb] with T ht
      exact (triangle_box_sandwich T hr).2.trans (mul_le_mul_of_nonneg_left ht hr.le)
    have hv := variance_upper_of_triangle hr (show 0 < r * (c / 2) by positivity) he
    refine ⟨r,hr,?_⟩
    filter_upwards [hv] with T ht
    linarith only [ht]

private theorem cutoff_error_tendsto {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => truncatedIntervalMean 2 T (-r) r - actualIntervalMean T (-r) r)
      atTop (𝓝 0) := by
  simpa only [phaseMoment_zero,Complex.ofReal_re] using
    fixed_cutoff_zeroMode_error (X := 2) (by norm_num) (fun _ => 2) (fun _ => 3)
      (show -r ≤ r by linarith)

/-- The raw signed cutoff can be used at a single fixed radius for each
tolerance. The sign of the tail is left intact in the exact finite formula. -/
theorem sparseVarianceUpper_iff_cutoffTwo_boxes :
    SparseVarianceUpper ↔ SmallFixedBoxes (fun T r => truncatedIntervalMean 2 T (-r) r) := by
  rw [sparseVarianceUpper_iff_closed_boxes]
  constructor
  · intro h c hc
    obtain ⟨r,hr,hb⟩ := h _ (half_pos hc)
    refine ⟨r,hr,?_⟩
    filter_upwards [hb,(cutoff_error_tendsto hr.le).eventually_lt_const (half_pos hc)] with T ht he
    linarith only [ht,he]
  · intro h c hc
    obtain ⟨r,hr,hb⟩ := h _ (half_pos hc)
    refine ⟨r,hr,?_⟩
    filter_upwards [hb,(cutoff_error_tendsto hr.le).eventually_const_lt (neg_lt_zero.mpr (half_pos hc))]
      with T ht he
    linarith only [ht,he]

private theorem dyadic_radii_tendsto :
    Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Equivalent sequential test on all positive collapsing radii. Including
the origin is essential. Neither the height sequence nor the radius sequence
is required to be monotone. -/
theorem sparseVarianceUpper_iff_shrinking_boxes :
    SparseVarianceUpper ↔ ∀ t u : ℕ → ℝ, Tendsto t atTop atTop →
      (∀ n, 0 < u n) → Tendsto u atTop (𝓝 0) →
      Tendsto (fun n => actualIntervalMean (t n) (-(u n)) (u n)) atTop (𝓝 0) := by
  rw [sparseVarianceUpper_iff_closed_boxes]
  constructor
  · intro H t u ht hu hlim
    apply Metric.tendsto_nhds.mpr
    intro c hc
    obtain ⟨r,hr,hb⟩ := H _ (half_pos hc)
    filter_upwards [ht.eventually hb,hlim.eventually_lt_const hr] with n hn hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (closedCount_nonneg _ _)]
    exact ((closedCount_mono _ hw.le).trans hn).trans_lt (half_lt_self hc)
  · intro H c hc
    by_contra h
    have bad (n : ℕ) : ∃ T : ℝ, n ≤ T ∧
        c < actualIntervalMean T (-((1 / 2 : ℝ) ^ n)) ((1 / 2 : ℝ) ^ n) := by
      by_contra! hb
      exact h ⟨(1 / 2 : ℝ) ^ n, by positivity, eventually_atTop.mpr ⟨(n : ℝ),hb⟩⟩
    choose t ht hb using bad
    have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
    have hf := (H t _ ht' (fun _ => by positivity) dyadic_radii_tendsto).eventually_lt_const hc
    obtain ⟨n,hn⟩ := hf.exists
    exact (hb n).not_gt hn

private theorem horizontal_error_tendsto {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => actualIntervalMean T (-r) r - horizontalMean T (-r) r)
      atTop (𝓝 (2 * r - 1)) := by
  simpa only [selfWeight,if_pos (show -r ≤ 0 ∧ 0 ≤ r from ⟨neg_nonpos.mpr hr,hr⟩),show r - -r = 2 * r by ring] using
    actual_sub_horizontal_tendsto (show -r ≤ r by linarith)

/-- A quantitative rule for transferring a particular fixed radius r. The
budget 2r is the smooth box width. Strict slack pays for all errors at that
same radius, so the conclusion retains r as its witness. -/
theorem variance_upper_at_horizontal_radius {r b c : ℝ} (hr : 0 < r)
    (hslack : 2 * r + b < c)
    (hH : ∀ᶠ T : ℝ in atTop, horizontalMean T (-r) r ≤ 1 + b) :
    ∀ᶠ T : ℝ in atTop, variance T (r / scale T) ≤ r - r ^ 2 + c * r := by
  let δ := (c - (2 * r + b)) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hslack)
  have hA : ∀ᶠ T : ℝ in atTop, triangle T r ≤ r * (2 * r + b + δ) := by
    filter_upwards [hH,(horizontal_error_tendsto hr.le).eventually_lt_const
      (lt_add_of_pos_right (2 * r - 1) hd)] with T ht he
    apply (triangle_box_sandwich T hr).2.trans
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith only [ht,he]
  have h := variance_upper_of_triangle hr (mul_pos hr hd) hA
  filter_upwards [h] with T ht
  dsimp [δ] at ht
  linarith only [ht]

/-- Exact remaining horizontal condition. Dyadic radii may be chosen as
small as desired, independently of T. The threshold one is the self-label. -/
theorem sparseVarianceUpper_iff_horizontal :
    SparseVarianceUpper ↔ ∀ c : ℝ, 0 < c → ∀ J : ℕ, ∃ j ≥ J,
      ∀ᶠ T : ℝ in atTop, horizontalMean T (-((1 / 2 : ℝ) ^ j)) ((1 / 2 : ℝ) ^ j) ≤ 1 + c := by
  rw [sparseVarianceUpper_iff_closed_boxes]
  constructor
  · intro H c hc J
    obtain ⟨r,hr,hb⟩ := H _ (half_pos hc)
    obtain ⟨j,hJ,hj⟩ := ((eventually_ge_atTop J).and
      (dyadic_radii_tendsto.eventually_lt_const hr)).exists
    let u := (1 / 2 : ℝ) ^ j
    have hu : 0 < u := by dsimp [u]; positivity
    refine ⟨j,hJ,?_⟩
    filter_upwards [hb,(horizontal_error_tendsto hu.le).eventually_const_lt
      (show 2 * u - 1 - c / 2 < 2 * u - 1 by linarith)] with T ht he
    change horizontalMean T (-u) u ≤ 1 + c
    linarith only [closedCount_mono T (show u ≤ r from hj.le),he,ht,hu]
  · intro H c hc
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (dyadic_radii_tendsto.eventually_lt_const
      (show 0 < c / 8 by positivity))
    obtain ⟨j,hj,hb⟩ := H (c / 4) (by positivity) J
    let u := (1 / 2 : ℝ) ^ j
    have hu : 0 < u := by dsimp [u]; positivity
    refine ⟨u,hu,?_⟩
    filter_upwards [hb,(horizontal_error_tendsto hu.le).eventually_lt_const
      (show 2 * u - 1 < 2 * u - 1 + c / 4 by linarith)] with T ht he
    change horizontalMean T (-u) u ≤ 1 + c / 4 at ht
    have hsmall : u < c / 8 := hJ j hj
    linarith only [hsmall,ht,he,hc]

/-- The obstruction already at radius zero is the excess of the sum of
squared total height multiplicities over the block size. -/
theorem height_squares_of_sparseVarianceUpper (H : SparseVarianceUpper) :
    Tendsto (fun T => ((∑ τ ∈ OrdinateCollisionCertificate.ordinateSupport (blockRankHeight T),
      (OrdinateCollisionCertificate.ordinateMultiplicity (blockRankHeight T) τ) ^ 2 : ℕ) : ℝ) /
      ((ranks T).card : ℝ)) atTop (𝓝 1) := by
  have hb := sparseVarianceUpper_iff_closed_boxes.mp H
  have hz : Tendsto (fun T => actualIntervalMean T 0 0) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro c hc
    obtain ⟨r,hr,he⟩ := hb _ (half_pos hc)
    filter_upwards [he] with T ht
    have h0 := closedCount_mono T hr.le
    simp only [neg_zero] at h0
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by simpa only [neg_zero] using closedCount_nonneg T 0)]
    exact (h0.trans ht).trans_lt (half_lt_self hc)
  have h := hz.add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2 * Real.pi),eventually_anchor_nonempty] with T ht hn
  rw [← horizontalJump_eq_height_squares ht hn]
  have hs := actual_zeroMode_edge_split (l := 0) (r := 0) ht le_rfl hn
  simp [smoothEdgeMean,anchorMean,selfWeight] at hs
  linarith only [hs]

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.sparseVarianceUpper_iff_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseVarianceUpper_iff_horizontal

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.sparseVarianceUpper_iff_shrinking_boxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseVarianceUpper_iff_shrinking_boxes

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.height_squares_of_sparseVarianceUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms height_squares_of_sparseVarianceUpper

end RiemannResearch.Analysis.DyadicGapVarianceDuality
