import RiemannResearch.Analysis.DyadicPrimeGapBoundaryWidth
import RiemannResearch.Analysis.BandBulk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Horizontal argument criterion at Euler cutoff two

The mean of the smooth signed increment on each fixed closed dyadic gap
interval tends to its unfolded length. Clipping both endpoints and keeping
analytic multiplicity leaves only the one-sided horizontal increment at the
sampled ordinates. Its required limit includes the self-label correction
and the integral of the squared sine kernel. This last estimate is open.

The folded contour and the vertical gamma estimate come from the project's
`BandContourSplit` and `BandBulk` modules. The sine target is the order-two
case of Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441. -/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicPrimeGapZeroMode
open MontgomeryPrimeTrace MontgomeryPositiveGap

private theorem bulkDensity_window :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T t : ℝ}, 1 ≤ T → t ∈ Icc T (2 * T) →
      |bandBulkDensity t - scale T| ≤ K := by
  obtain ⟨B, hB, hb⟩ := bandBulkDensity_sub_scale
  let c := (Real.log 2 + Real.log (2 * Real.pi)) / (2 * Real.pi)
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ c := div_nonneg (add_nonneg h2 hpi) (by positivity)
  refine ⟨B + c, add_nonneg hB hc, ?_⟩
  intro T t hT ht
  have hp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have ht0 := hp.trans_le ht.1
  have hlo := Real.log_le_log hp ht.1
  have hhi := Real.log_le_log ht0 ht.2
  rw [Real.log_mul (by norm_num) hp.ne'] at hhi
  have he : unfoldingScale t - scale T =
      (Real.log t - Real.log T + Real.log (2 * Real.pi)) / (2 * Real.pi) := by
    unfold unfoldingScale scale
    rw [Real.log_div hp.ne' (by positivity)]
    ring
  have hs : |unfoldingScale t - scale T| ≤ c := by
    rw [he, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact (abs_sub_le (bandBulkDensity t) (unfoldingScale t) (scale T)).trans
    (add_le_add (hb (hT.trans ht.1)) hs)

private theorem primitive_error {T K a b : ℝ} (ha : T ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 * T) (hk : ∀ t ∈ Icc T (2 * T), |bandBulkDensity t - scale T| ≤ K) :
    |bandBulkPrimitive b - bandBulkPrimitive a - scale T * (b - a)| ≤ K * |b - a| := by
  have hF : (∫ t in a..b, (bandBulkDensity t - scale T)) =
      (bandBulkPrimitive b - scale T * b) - (bandBulkPrimitive a - scale T * a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      exact (bandBulkPrimitive_deriv t).sub (by simpa using (hasDerivAt_id t).const_mul (scale T))
    · exact (continuous_bandBulkDensity.sub continuous_const).intervalIntegrable a b
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := K)
    (f := fun t => bandBulkDensity t - scale T) (by
      intro t ht
      rw [uIoc_of_le hab] at ht
      simpa only [Real.norm_eq_abs] using hk t ⟨ha.trans ht.1.le, ht.2.trans hb⟩)
  rw [hF, Real.norm_eq_abs] at h
  rwa [show bandBulkPrimitive b - bandBulkPrimitive a - scale T * (b - a) =
      (bandBulkPrimitive b - scale T * b) - (bandBulkPrimitive a - scale T * a) by ring]

/-- Integrated smooth-contour error for the unfolding log(T)/(2π), uniformly
over subintervals of the physical dyadic block. -/
theorem bulkPrimitive_dyadic_increment :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T a b : ℝ}, 1 ≤ T → T ≤ a → a ≤ b → b ≤ 2*T →
      |bandBulkPrimitive b - bandBulkPrimitive a - unfoldingScale T*(b-a)| ≤ K*(b-a) := by
  obtain ⟨B,hB,hbound⟩ := bulkDensity_window
  let c := Real.log (2*Real.pi)/(2*Real.pi)
  refine ⟨B+|c|,add_nonneg hB (abs_nonneg _),?_⟩
  intro T a b hT ha hab hb
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hc : unfoldingScale T = scale T+c := by
    unfold unfoldingScale scale c
    rw [Real.log_div hT0.ne' (by positivity)]
    ring
  have he := primitive_error ha hab hb (fun t ht => hbound hT ht)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at he
  calc
    _ = |(bandBulkPrimitive b - bandBulkPrimitive a - scale T*(b-a)) - c*(b-a)| := by
      rw [hc]
      congr 1
      ring
    _ ≤ _ := abs_sub _ _
    _ ≤ (B+|c|)*(b-a) := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hab),add_mul]
      exact add_le_add he le_rfl

/-- The local density differs by a bounded amount from the common dyadic unfolding
slope. After integrating, the error is bounded by the physical interval width. -/
theorem smoothEdgeMean_error :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T l r : ℝ}, 2 * Real.pi < T → l ≤ r → (signedRanks T).Nonempty →
      |smoothEdgeMean T l r - anchorMean T (scaledWidth T l r)| ≤ K * ((r - l) / scale T) := by
  obtain ⟨K, hK, hk⟩ := bulkDensity_window
  refine ⟨K, hK, ?_⟩
  intro T l r hT hlr hne
  have hL := scale_pos hT
  let f := fun x => bandBulkPrimitive (clip T (x + r / scale T)) -
    bandBulkPrimitive (clip T (x + l / scale T))
  let C := K * ((r - l) / scale T)
  have hpoint (x : ℝ) : |f x - scaledWidth T l r x| ≤ C := by
    have ho := div_le_div_of_nonneg_right hlr hL.le
    have hab : clip T (x + l / scale T) ≤ clip T (x + r / scale T) :=
      max_le_max_left _ (min_le_min_left _ (by linarith))
    have hh : clip T (x + r / scale T) ≤ 2 * T :=
      max_le (by linarith [Real.pi_pos]) (min_le_left _ _)
    exact (primitive_error (le_max_left _ _) hab hh (fun t ht =>
      hk (by linarith [Real.pi_gt_three]) ht)).trans
      (mul_le_mul_of_nonneg_left (clipped_length_bound hL hlr x) hK)
  change |anchorMean T f - anchorMean T (scaledWidth T l r)| ≤ C
  rw [← anchorMean_sub]
  apply abs_le.mpr
  constructor
  · calc
      -C = anchorMean T (fun _ => -C) := (anchorMean_const hne _).symm
      _ ≤ _ := anchorMean_mono T (fun x => (abs_le.mp (hpoint x)).1)
  · calc
      _ ≤ anchorMean T (fun _ => C) := anchorMean_mono T (fun x => (abs_le.mp (hpoint x)).2)
      _ = _ := anchorMean_const hne _

theorem smoothEdgeMean_tendsto {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => smoothEdgeMean T l r) atTop (𝓝 (r - l)) := by
  obtain ⟨K, _, hk⟩ := smoothEdgeMean_error
  have he : Tendsto (fun T => smoothEdgeMean T l r - anchorMean T (scaledWidth T l r))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using
      (scale_atTop.const_div_atTop (r - l)).const_mul K)
    filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty] with T ht hne
    simpa only [Real.norm_eq_abs] using hk ht hlr hne
  simpa only [sub_add_cancel, zero_add] using he.add (scaledWidthMean_tendsto hlr)

theorem actual_sub_horizontal_tendsto {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => actualIntervalMean T l r - horizontalMean T l r)
      atTop (𝓝 ((r - l) - selfWeight l r)) := by
  refine ((smoothEdgeMean_tendsto hlr).sub_const (selfWeight l r)).congr' ?_
  filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty] with T ht hne
  rw [actual_zeroMode_edge_split ht hlr hne]
  ring

/-- Quantitative error in the signed subtraction. The first term is proportional to
the physical width, and the second is the cost of anchors in the endpoint strips. -/
theorem cutoffTwo_horizontal_error :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ {l r : ℝ}, l ≤ r → ∀ᶠ T : ℝ in atTop,
      |truncatedIntervalMean 2 T l r - horizontalMean T l r - ((r - l) - selfWeight l r)| ≤
        K * ((r - l) / scale T) + (r - l) * (C / T) := by
  obtain ⟨B, hB, hb⟩ := smoothEdgeMean_error
  obtain ⟨C, hC, hc⟩ := scaledWidthMean_loss_rate
  refine ⟨tailRate 2 + B, C, add_nonneg (tailRate_nonneg _) hB, hC, ?_⟩
  intro l r hlr
  filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty, hc hlr]
    with T ht hne hclip
  let z := truncatedIntervalMean 2 T l r - actualIntervalMean T l r
  let b := smoothEdgeMean T l r - anchorMean T (scaledWidth T l r)
  let d := (r - l) - anchorMean T (scaledWidth T l r)
  have hz : |z| ≤ tailRate 2 * ((r - l) / scale T) :=
    truncatedIntervalMean_error (by norm_num) ht hlr
  have hbb : |b| ≤ B * ((r - l) / scale T) := hb ht hlr hne
  have hd : |d| ≤ (r - l) * (C / T) := by
    change |(r - l) - anchorMean T (scaledWidth T l r)| ≤ _
    rw [abs_of_nonneg hclip.1]
    exact hclip.2
  have hid : truncatedIntervalMean 2 T l r - horizontalMean T l r - ((r - l) - selfWeight l r)
      = z + b - d := by
    dsimp only [z,b,d]
    rw [actual_zeroMode_edge_split ht hlr hne]
    ring
  rw [hid]
  calc
    _ ≤ |z + b| + |d| := abs_sub _ _
    _ ≤ |z| + |b| + |d| := by linarith only [abs_add_le z b]
    _ ≤ _ := by linarith only [hz, hbb, hd]

/-- Unconditional cancellation for the actual cutoff-two three-edge comparison. -/
theorem cutoffTwo_sub_horizontal_tendsto {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => truncatedIntervalMean 2 T l r - horizontalMean T l r)
      atTop (𝓝 ((r - l) - selfWeight l r)) := by
  have hd : Tendsto (fun T => truncatedIntervalMean 2 T l r - actualIntervalMean T l r)
      atTop (𝓝 0) := by
    simpa only [phaseMoment_zero, Complex.ofReal_re] using
      fixed_cutoff_zeroMode_error (X := 2) (by norm_num) (fun _ => 2) (fun _ => 3) hlr
  have h := hd.add (actual_sub_horizontal_tendsto hlr)
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun T => ?_)
  dsimp
  ring

private theorem target_sub_width (l r : ℝ) :
    (∫ u in l..r, DyadicAnchoredSinePairs.sineDensity u) - ((r - l) - selfWeight l r) =
      selfWeight l r - ∫ u in l..r, Real.sinc (Real.pi * u) ^ 2 := by
  have hi : IntervalIntegrable (fun u : ℝ => Real.sinc (Real.pi * u) ^ 2) volume l r :=
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable l r
  simp only [DyadicAnchoredSinePairs.sineDensity,
    intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul, mul_one]
  ring

/-- The sharp arithmetic obligation is a horizontal integral at two anchored heights.
The two-variable modular phases can follow any prime growth schedules at the zero mode. -/
theorem zeroMode_sine_iff_horizontal_argument (p q : ℝ → ℕ) {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => phaseMoment (p T) (q T) 0 0 T l r) atTop
      (𝓝 ((∫ u in l..r, DyadicAnchoredSinePairs.sineDensity u : ℝ) : ℂ)) ↔
    Tendsto (fun T => horizontalMean T l r) atTop
      (𝓝 (selfWeight l r - ∫ u in l..r, Real.sinc (Real.pi * u) ^ 2)) := by
  rw [zeroMode_sine_iff_fixed_cutoff (X := 2) (by norm_num) p q hlr, ← target_sub_width]
  have h := cutoffTwo_sub_horizontal_tendsto hlr
  constructor
  · intro ht
    simpa only [sub_sub_cancel] using ht.sub h
  · intro hh
    have hr := hh.add h
    rw [sub_add_cancel] at hr
    refine hr.congr' (Eventually.of_forall fun T => ?_)
    dsimp
    ring

/-- For the zero-width interval the requested law requires mean jump exactly one. -/
theorem zeroGap_limit_iff_horizontal_jump_one (p q : ℝ → ℕ) :
    Tendsto (fun T => phaseMoment (p T) (q T) 0 0 T 0 0) atTop (𝓝 0) ↔
    Tendsto (fun T => horizontalMean T 0 0) atTop (𝓝 1) := by
  simpa [selfWeight] using zeroMode_sine_iff_horizontal_argument p q (l := 0) (r := 0) le_rfl

private theorem weight_reflect (T l r : ℝ) (i j : ℕ) :
    weight T (-r) (-l) i j = weight T l r j i := by
  unfold weight
  rw [show scale T * (ActualZeroOrdinate.cutoffOrdinate (2 * T) j -
        ActualZeroOrdinate.cutoffOrdinate (2 * T) i) =
      -(scale T * (ActualZeroOrdinate.cutoffOrdinate (2 * T) i -
        ActualZeroOrdinate.cutoffOrdinate (2 * T) j)) by ring]
  simp only [neg_le_neg_iff, and_comm]

/-- Reversing the ordered pair gives exact symmetry for closed intervals with endpoint ties. -/
theorem actualIntervalMean_reflect (T l r : ℝ) :
    actualIntervalMean T (-r) (-l) = actualIntervalMean T l r := by
  let S := ranks T
  have he (f : ℕ → ℕ → ℝ) :
      (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) =
      (∑ i ∈ S, ∑ j ∈ S, f i j) - ∑ i ∈ S, f i i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact eq_sub_of_add_eq (Finset.sum_erase_add S (f i) hi)
  let f := weight T l r
  have hswap : (∑ i ∈ S, ∑ j ∈ S, f j i) = ∑ i ∈ S, ∑ j ∈ S, f i j := Finset.sum_comm
  simp only [actualIntervalMean, weight_reflect]
  change (∑ i ∈ S, ∑ j ∈ S.erase i, f j i) / _ = (∑ i ∈ S, ∑ j ∈ S.erase i, f i j) / _
  rw [he (fun i j => f j i), he f, hswap]

/-- The antisymmetric part of the horizontal reading tends to zero without a sine hypothesis. -/
theorem horizontalMean_reflection_difference {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => horizontalMean T l r - horizontalMean T (-r) (-l)) atTop (𝓝 0) := by
  have h := (actual_sub_horizontal_tendsto (neg_le_neg hlr)).sub (actual_sub_horizontal_tendsto hlr)
  have hself : selfWeight (-r) (-l) = selfWeight l r := by simp [selfWeight, and_comm]
  rw [hself, show -l - -r = r - l by ring, sub_self] at h
  refine h.congr' (Eventually.of_forall fun T => ?_)
  dsimp
  rw [actualIntervalMean_reflect]
  ring

/-- info: 'RiemannResearch.Analysis.DyadicPrimeGapZeroMode.cutoffTwo_horizontal_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoffTwo_horizontal_error

/-- info: 'RiemannResearch.Analysis.DyadicPrimeGapZeroMode.zeroMode_sine_iff_horizontal_argument' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroMode_sine_iff_horizontal_argument

/-- info: 'RiemannResearch.Analysis.DyadicPrimeGapZeroMode.horizontalMean_reflection_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizontalMean_reflection_difference

end RiemannResearch.Analysis.DyadicPrimeGapZeroMode
