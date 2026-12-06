import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.TruncatedPrimeCountingWindow
import RiemannResearch.Analysis.DemodulatedPrimeRightEdge
import RiemannResearch.Analysis.ShiftedXiZeroCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A fixed Euler cutoff in the dyadic zero-mode contour

Only the right vertical prime series is truncated. The other three edges retain their
actual signed readings. The omitted series contributes its increment across each
clipped interval. Its first absolute moment here is bounded by the physical width,
uniformly in the center. Thus one may fix the prime cutoff before taking the bulk
limit, without determining the value of that limit. -/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicPrimeGapZeroMode
open ActualZeroOrdinate PrimeCountingWindow ZeroOrdinate

private theorem oneEmpty : cutoff 1 = ∅ :=
  ShiftedXiZeroCount.cutoff_empty_through_twelve (by norm_num)

/-- Coefficient of the physical width in the omitted right-edge estimate. -/
def tailRate (X : ℕ) : ℝ := 1 / (2 * Real.pi) * ∑' k : ℕ, mangoldtSquareCoeff (k + (X + 1))

theorem tailRate_nonneg (X : ℕ) : 0 ≤ tailRate X :=
  mul_nonneg (by positivity) (tsum_nonneg (fun _ => mangoldtSquareCoeff_nonneg _))

theorem prefixCorrection_length (X : ℕ) (a b : ℝ) :
    ‖prefixCorrection X a b‖ ≤ tailRate X * |b - a| := by
  let c := fun k : ℕ => mangoldtSquareCoeff (k + (X + 1))
  let f := fun k : ℕ => (c k : ℂ) * finitePhaseKernel a b (-Real.log (k + (X + 1) : ℕ))
  have hc : Summable c := (summable_nat_add_iff (X + 1)).2 summable_mangoldtSquareCoeff
  have hb := hc.mul_right |b - a|
  have h (k : ℕ) : ‖f k‖ ≤ c k * |b - a| := by
    rw [show f k = (c k : ℂ) * finitePhaseKernel a b (-Real.log (k + (X + 1) : ℕ)) from rfl,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mangoldtSquareCoeff_nonneg _)]
    exact mul_le_mul_of_nonneg_left (norm_finitePhaseKernel_le_abs_length _ _ _)
      (mangoldtSquareCoeff_nonneg _)
  have hn := Summable.of_nonneg_of_le (fun k => norm_nonneg (f k)) h hb
  have H : ‖∑' k, f k‖ ≤ (∑' k, c k) * |b - a| := by
    simpa only [tsum_mul_right] using (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum h hb)
  change ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑' k, f k‖ ≤ (1 / (2 * Real.pi) * (∑' k, c k)) * |b - a|
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)), mul_assoc]
  exact mul_le_mul_of_nonneg_left H (by positivity)

/-- Nearest-integer readings of the truncated prefix recover every inclusive rank.
This also applies to the ranks that supply the anchors of the two-endpoint sum. -/
theorem rounded_truncatedPrefix {X : ℕ} (hX : 1 ≤ X) (y : ℝ) :
    (⌊truncatedPrefix X 1 y + 1 / 2⌋₊ : ℝ) = primePrefix 1 y := by
  rw [primePrefix_eq_count (by norm_num) oneEmpty]
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hpi : 2 < Real.pi * X := calc
    2 < Real.pi * 1 := by linarith [Real.pi_gt_three]
    _ ≤ _ := mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  have hhalf : 1 / (Real.pi * X) < 1 / 2 :=
    (div_lt_iff₀ (by linarith : 0 < Real.pi * X)).mpr (by linarith)
  have ha := abs_lt.mp
    ((abs_truncatedPrefix_sub_count_le hX (by norm_num) oneEmpty y).trans_lt hhalf)
  have hn : 0 ≤ (Ncount 0 y : ℝ) := by positivity
  have hfloor : ⌊truncatedPrefix X 1 y + 1 / 2⌋₊ = Ncount 0 y :=
    (Nat.floor_eq_iff (by linarith : 0 ≤ truncatedPrefix X 1 y + 1 / 2)).mpr
      ⟨by linarith [ha.1],by linarith [ha.2]⟩
  exact_mod_cast hfloor

/-- Physical clipping to both ends of the dyadic observation block. -/
def clip (T y : ℝ) := max T (min (2 * T) y)

private theorem clip_sub_le (T : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    |clip T y - clip T x| ≤ y - x := by
  have hm : clip T x ≤ clip T y := max_le_max_left _ (min_le_min_left _ hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  simp only [clip, max_def, min_def]
  split_ifs <;> linarith

private theorem signedCDF_clip (T y : ℝ) :
    signedCDF T y = (Ncount 0 (clip T y) : ℝ) - Ncount 0 T := by
  simp only [signedCDF, primePrefix_eq_count (by norm_num) oneEmpty, Nat.floor_natCast]
  by_cases h : T ≤ min (2 * T) y
  · rw [clip, max_eq_right h, Nat.cast_sub (Ncount_mono le_rfl h)]
  · have hh := le_of_not_ge h
    rw [clip, max_eq_left hh, sub_self,
      Nat.sub_eq_zero_of_le (Ncount_mono le_rfl hh), Nat.cast_zero]

def truncatedCDF (X : ℕ) (T y : ℝ) : ℝ :=
  truncatedPrefix X 1 (clip T y) - truncatedPrefix X 1 T

def truncatedBefore (X : ℕ) (T y : ℝ) : ℝ := limUnder (𝓝[<] y) (truncatedCDF X T)

private def clippedTail (X : ℕ) (T y : ℝ) : ℝ := (prefixCorrection X T (clip T y)).re

private theorem clippedTail_cont {X : ℕ} (hX : 1 ≤ X) (T : ℝ) :
    Continuous (clippedTail X T) := by
  have hclip : Continuous (clip T) := continuous_const.max (continuous_const.min continuous_id)
  exact Complex.continuous_re.comp ((prefixCorrection_continuous hX T).comp hclip)

private theorem truncatedCDF_eq {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT : 1 ≤ T) (y : ℝ) :
    truncatedCDF X T y = signedCDF T y + clippedTail X T y := by
  have hty : T ≤ clip T y := le_max_left _ _
  rw [truncatedCDF, truncatedPrefix_sub_eq_window hX (by norm_num) oneEmpty hT hty,
    signedCDF_clip, Ncount_add (show 0 ≤ T by linarith) hty, Nat.cast_add, clippedTail]
  ring

private theorem truncatedBefore_eq {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT : 1 ≤ T) (y : ℝ) :
    truncatedBefore X T y = signedBefore T y + clippedTail X T y := by
  have hl : Tendsto (fun v => signedBefore T y + clippedTail X T v) (𝓝[<] y)
      (𝓝 (signedBefore T y + clippedTail X T y)) :=
    tendsto_const_nhds.add (((clippedTail_cont hX T).tendsto y).mono_left nhdsWithin_le_nhds)
  apply (hl.congr' _).limUnder_eq
  filter_upwards [signedCDF_eventually_left T y] with v hv
  rw [truncatedCDF_eq hX hT, hv]

/-- Replace the two endpoint readings by the actual truncated signed contour, with
the same decoded anchors and with the same deletion of the self-pair. -/
def truncatedIntervalMean (X : ℕ) (T l r : ℝ) : ℝ :=
  (∑ i ∈ signedRanks T, (
    truncatedCDF X T (primeLabelHeight 1 (2 * T) i + r / scale T) -
    truncatedBefore X T (primeLabelHeight 1 (2 * T) i + l / scale T) -
      (if l ≤ 0 ∧ 0 ≤ r then 1 else 0))) / ((signedRanks T).card : ℝ)

private def tailMean (X : ℕ) (T l r : ℝ) : ℝ :=
  (∑ i ∈ signedRanks T, (prefixCorrection X
    (clip T (primeLabelHeight 1 (2 * T) i + l / scale T))
    (clip T (primeLabelHeight 1 (2 * T) i + r / scale T))).re) / ((signedRanks T).card : ℝ)

/-- Exact signed remainder after averaging the two clipped endpoint readings. -/
theorem truncatedIntervalMean_sub_signed {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT : 1 ≤ T) (l r : ℝ) :
    truncatedIntervalMean X T l r - signedIntervalMean T l r =
      (∑ i ∈ signedRanks T, (prefixCorrection X
        (clip T (primeLabelHeight 1 (2 * T) i + l / scale T))
        (clip T (primeLabelHeight 1 (2 * T) i + r / scale T))).re) /
      ((signedRanks T).card : ℝ) := by
  unfold truncatedIntervalMean signedIntervalMean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [truncatedCDF_eq hX hT, truncatedBefore_eq hX hT]
  have he := congrArg Complex.re (prefixCorrection_add_adjacent hX T
    (clip T (primeLabelHeight 1 (2 * T) i + l / scale T))
    (clip T (primeLabelHeight 1 (2 * T) i + r / scale T)))
  simp only [Complex.add_re] at he
  unfold clippedTail
  linarith only [he]

private theorem tailMean_bound (X : ℕ) {T l r : ℝ} (hL : 0 < scale T) (hlr : l ≤ r) :
    |tailMean X T l r| ≤ tailRate X * ((r - l) / scale T) := by
  let S := signedRanks T
  let coeff := tailRate X * ((r - l) / scale T)
  have hc : 0 ≤ coeff := mul_nonneg (tailRate_nonneg X) (div_nonneg (sub_nonneg.mpr hlr) hL.le)
  let f := fun i : ℕ => (prefixCorrection X (clip T (primeLabelHeight 1 (2 * T) i + l / scale T))
    (clip T (primeLabelHeight 1 (2 * T) i + r / scale T))).re
  have hf (i : ℕ) : |f i| ≤ coeff := by
    let u := primeLabelHeight 1 (2 * T) i
    have ho : u + l / scale T ≤ u + r / scale T := by
      linarith [div_le_div_of_nonneg_right hlr hL.le]
    have hb := clip_sub_le T ho
    have he : (u + r / scale T) - (u + l / scale T) = (r - l) / scale T := by ring
    rw [he] at hb
    exact (Complex.abs_re_le_norm _).trans ((prefixCorrection_length X _ _).trans
      (mul_le_mul_of_nonneg_left hb (tailRate_nonneg X)))
  change |(∑ i ∈ S, f i) / (S.card:ℝ)| ≤ coeff
  by_cases hz : S.card = 0
  · simpa [hz] using hc
  · have hp : 0 < (S.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    calc
      |∑ i ∈ S, f i| ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, coeff := Finset.sum_le_sum (fun i _ => hf i)
      _ = _ := by simp [mul_comm]

/-- The bound keeps the width of the interval after the two endpoint corrections cancel. -/
theorem truncatedIntervalMean_error {X : ℕ} (hX : 1 ≤ X) {T l r : ℝ}
    (hT : 2 * Real.pi < T) (hlr : l ≤ r) :
    |truncatedIntervalMean X T l r - actualIntervalMean T l r| ≤
      tailRate X * ((r - l) / scale T) := by
  rw [actualIntervalMean_eq_signed hT hlr,
    truncatedIntervalMean_sub_signed hX (by linarith [Real.pi_gt_three])]
  exact tailMean_bound X (scale_pos hT) hlr

theorem scale_atTop : Tendsto scale atTop atTop := by
  exact (Real.tendsto_log_atTop.comp
    ((tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop).atTop_div_const
      (by positivity : 0 < 2 * Real.pi))).atTop_div_const (by positivity : 0 < 2 * Real.pi)

/-- For every fixed right-edge cutoff, including two, the unrounded contour error
tends to zero on every fixed closed gap interval. The sine value remains open. -/
theorem fixed_cutoff_zeroMode_error {X : ℕ} (hX : 1 ≤ X) (p q : ℝ → ℕ) {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => truncatedIntervalMean X T l r - (phaseMoment (p T) (q T) 0 0 T l r).re)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun T => tailRate X * ((r - l) / scale T)) atTop (𝓝 0) := by
    simpa using (scale_atTop.const_div_atTop (r - l)).const_mul (tailRate X)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T hT
  rw [phaseMoment_zero, Complex.ofReal_re, Real.norm_eq_abs]
  exact truncatedIntervalMean_error hX hT hlr

/-- The continuous right-edge correction preserves all jumps exactly, at arbitrary gaps. -/
theorem truncatedIntervalMean_singleton {X : ℕ} (hX : 1 ≤ X) {T : ℝ}
    (hT : 2 * Real.pi < T) (u : ℝ) :
    truncatedIntervalMean X T u u = actualIntervalMean T u u := by
  have ha : |truncatedIntervalMean X T u u - actualIntervalMean T u u| ≤ 0 := by
    simpa using (truncatedIntervalMean_error hX hT (l := u) (r := u) le_rfl)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ha (abs_nonneg _)))

/-- A fixed Euler cutoff suffices for the arithmetic criterion. The pair-limit estimate
on the right is still required for the actual zeros. -/
theorem zeroMode_sine_iff_fixed_cutoff {X : ℕ} (hX : 1 ≤ X) (p q : ℝ → ℕ)
    {l r : ℝ} (hlr : l ≤ r) :
    Tendsto (fun T => phaseMoment (p T) (q T) 0 0 T l r) atTop
      (𝓝 ((∫ u in l..r, DyadicAnchoredSinePairs.sineDensity u : ℝ) : ℂ)) ↔
    Tendsto (fun T => truncatedIntervalMean X T l r) atTop
      (𝓝 (∫ u in l..r, DyadicAnchoredSinePairs.sineDensity u)) := by
  rw [closed_zeroMode_sine_iff_signed p q hlr]
  have he : Tendsto (fun T => truncatedIntervalMean X T l r - signedIntervalMean T l r)
      atTop (𝓝 0) := by
    refine (fixed_cutoff_zeroMode_error hX p q hlr).congr' ?_
    filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T hT
    rw [zeroMode_eq_signed (p T) (q T) hT hlr, Complex.ofReal_re]
  constructor
  · intro hs
    simpa only [sub_add_cancel, zero_add] using he.add hs
  · intro ht
    simpa only [sub_sub_cancel, sub_zero] using ht.sub he

/-- info: 'RiemannResearch.Analysis.DyadicPrimeGapZeroMode.fixed_cutoff_zeroMode_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_cutoff_zeroMode_error

/-- info: 'RiemannResearch.Analysis.DyadicPrimeGapZeroMode.zeroMode_sine_iff_fixed_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroMode_sine_iff_fixed_cutoff

end RiemannResearch.Analysis.DyadicPrimeGapZeroMode
