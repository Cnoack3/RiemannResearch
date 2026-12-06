import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.DyadicFujiiEndpointEstimate
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.ActualZeroHeightTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Observed means and microscopic number variance on a dyadic block

The scale is the slope of the smooth counting term at T. The physical width of
an unfolded interval of length r is r / scale T. The mean and both endpoint
strips are retained in the exact identities before taking fixed - width limits.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate OrdinateWindowVariance DyadicPrimeGapZeroMode MontgomeryPositiveGap

theorem scale_ratio_one :
    Tendsto (fun T => scale T / unfoldingScale T) atTop (𝓝 1) := by
  let c := Real.log (2 * Real.pi) / (2 * Real.pi)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (DyadicAnchoredSinePairs.scale_grow.const_div_atTop c)
  apply (show Tendsto (fun T : ℝ => 1 - c / unfoldingScale T) atTop (𝓝 1) from
    by simpa only [sub_zero] using h).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  have hL := (DyadicAnchoredSinePairs.scale_pos ht).ne'
  have he : scale T = unfoldingScale T - c := by
    rw [scale, Real.log_div (by linarith : T ≠ 0) (by positivity : 2 * Real.pi ≠ 0)]
    unfold unfoldingScale c
    ring
  rw [he, sub_div, div_self hL]

theorem blockCard_eq {T : ℝ} (ht : 0 ≤ T) :
    ((ranks T).card : ℝ) = DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T) := by
  rw [DyadicAnchoredSinePairs.block_mass ht, ← signedRanks_eq, ranks_card_eq ht]

theorem contour_scale_intensity :
    Tendsto (fun T => ((ranks T).card : ℝ) / (T * scale T)) atTop (𝓝 1) := by
  have h := DyadicAnchoredSinePairs.anchor_intensity_one.div scale_ratio_one one_ne_zero
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from by simpa only [div_one] using h).congr'
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T ht
  have hp : 1 < T := by linarith [Real.pi_gt_three]
  rw [blockCard_eq (by linarith : 0 ≤ T)]
  change (DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T) / (T * unfoldingScale T)) /
    (scale T / unfoldingScale T) = DyadicAnchoredSinePairs.mass (DyadicAnchoredSinePairs.block T) /
      (T * scale T)
  field_simp [(DyadicAnchoredSinePairs.scale_pos hp).ne', (scale_pos ht).ne', (show T ≠ 0 by linarith)]

/-- Finite first-moment clipping. Only occurrences within one physical width
of T or 2T can change the mean from h times the block count divided by T. -/
theorem mean_bounds {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (hhT : h ≤ T) :
    h * (Ncount (T + h) (2 * T) : ℝ) / T ≤ mean T h ∧
    mean T h ≤ h * (Ncount T (2 * T + h) : ℝ) / T := by
  let C := 2 * T + h
  let w := fun y : ℝ => max (min T (C - y) - max 0 (2 * T - y)) 0
  let P := fun b y : ℝ => if y ≤ b then (1 : ℝ) else 0
  have point (y : ℝ) (hy : y ≤ C) :
      h * (P (2 * T) y - P (T + h) y) ≤ w y ∧ w y ≤ h * (P C y - P T y) := by
    have h0 : 0 ≤ w y := le_max_right _ _
    have h1 : w y ≤ h := by
      apply max_le _ hh
      have hmin := min_le_right T (C - y)
      have hmax := le_max_right 0 (2 * T - y)
      dsimp [C] at *
      linarith
    constructor
    · by_cases hL : y ≤ T + h
      · have hu : y ≤ 2 * T := by linarith
        simpa [P, hL, hu] using h0
      · by_cases hu : y ≤ 2 * T
        · have a : C - y ≤ T := by dsimp [C]; linarith
          have b : 0 ≤ 2 * T - y := by linarith
          simp only [P,if_pos hu,if_neg hL,sub_zero,mul_one,w,min_eq_right a,max_eq_right b]
          apply le_max_of_le_left
          dsimp [C]
          linarith
        · simpa [P,hu,hL] using h0
    · by_cases hl : y ≤ T
      · simp only [P,if_pos hy,if_pos hl,sub_self,mul_zero,w,max_le_iff,le_refl,and_true]
        linarith [min_le_left T (C - y),le_max_right 0 (2 * T - y)]
      · simpa [P,hy,hl] using h1
  have massEq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ C) :
      (∑ i ∈ labels T h, h * (P b (cutoffOrdinate C i) - P a (cutoffOrdinate C i))) =
        h * (Ncount a b : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    unfold labels P
    rw [prefix_sum hb, prefix_sum (hab.trans hb)]
    have hN := congrArg ((↑) : ℕ → ℝ) (Ncount_add (a:=0) ha hab)
    push_cast at hN
    congr 1
    linarith
  have hw : mean T h = (∑ i ∈ labels T h, w (cutoffOrdinate C i)) / T := by
    unfold mean
    simp_rw [count_eq_window ht.le hh]
    rw [integral_windowCount]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,coord,C]
    ring_nf
  have lo := Finset.sum_le_sum (s:=labels T h) (fun i _ => (point _ (cutoffOrdinate_le C i)).1)
  have hi := Finset.sum_le_sum (s:=labels T h) (fun i _ => (point _ (cutoffOrdinate_le C i)).2)
  rw [massEq (by linarith) (by linarith) (by dsimp [C]; linarith)] at lo
  rw [massEq ht.le (by dsimp [C]; linarith) le_rfl] at hi
  rw [hw]
  exact ⟨div_le_div_of_nonneg_right lo ht.le, div_le_div_of_nonneg_right hi ht.le⟩

/-- Uniform first-moment estimate, retaining the physical width in the error.
Only occurrences near the two block endpoints can change the comparison. -/
theorem mean_block_uniform_linear :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ T in atTop, 0 ≤ g T ∧
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        |mean T w - w * (Ncount T (2 * T) : ℝ) / T| ≤ w * g T := by
  obtain ⟨A,hA,hbound⟩ := exists_shortWindow_count_bound
  have herr : Tendsto (fun T : ℝ => 2 * A * ((Real.log 3 + Real.log T) / T)) atTop (𝓝 0) := by
    have h := (((tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop).const_div_atTop (Real.log 3)).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (2 * A)
    simpa only [id_eq,Pi.add_apply, ← add_div,add_zero,mul_zero] using h
  refine ⟨_,herr,?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with T ht
  have hpos : 0 < T := by linarith
  constructor
  · exact mul_nonneg (by linarith) (div_nonneg
      (add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith))) hpos.le)
  intro w h0 h1
  obtain ⟨lo,hi⟩ := mean_bounds hpos h0 (by linarith : w ≤ T)
  have hlo := congrArg ((↑) : ℕ → ℝ) (Ncount_add (a:=T) (b:=T + w) (c:=2 * T)
    (by linarith) (by linarith))
  have hhi := congrArg ((↑) : ℕ → ℝ) (Ncount_add (a:=T) (b:=2 * T) (c:=2 * T + w)
    (by linarith) (by linarith))
  push_cast at hlo hhi
  have bound (t : ℝ) (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * T) :
      (Ncount t (t + w):ℝ) ≤ 2 * A * (Real.log 3 + Real.log T) := by
    have hb := hbound t (t + w) ht0 (by linarith) (by linarith)
    have hl := Real.log_le_log (by linarith : 0 < t + 4) (show t + 4 ≤ 3 * T by linarith)
    rw [Real.log_mul (by norm_num) hpos.ne'] at hl
    exact hb.trans (mul_le_mul_of_nonneg_left hl (by linarith))
  have b1 := mul_le_mul_of_nonneg_left (bound T hpos.le (by linarith)) h0
  have b2 := mul_le_mul_of_nonneg_left (bound (2 * T) (by linarith) le_rfl) h0
  rw [abs_le]
  have e1 := (div_le_iff₀ hpos).mp lo
  have e2 := (le_div_iff₀ hpos).mp hi
  have dc : (mean T w - w * (Ncount T (2 * T) : ℝ) / T) * T =
      mean T w * T - w * (Ncount T (2 * T) : ℝ) := by
    rw [sub_mul,div_mul_cancel₀ _ hpos.ne']
  have ec : (w * (2 * A * ((Real.log 3 + Real.log T) / T))) * T =
      w * (2 * A * (Real.log 3 + Real.log T)) := by field_simp [hpos.ne'] <;> ring
  have hlow := congrArg (fun v : ℝ => w * v) hlo
  have hhigh := congrArg (fun v : ℝ => w * v) hhi
  simp only [mul_add] at hlow hhigh
  constructor <;> apply (mul_le_mul_iff_of_pos_right hpos).mp
  · rw [neg_mul,ec,dc]
    linarith only [hlow,b1,e1]
  · rw [ec,dc]
    linarith only [hhigh,b2,e2]

/-- The observed mean converges to the fixed unfolded width unconditionally. -/
theorem fixedWidth_mean {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => mean T (r / scale T)) atTop (𝓝 r) := by
  let w := fun T => r / scale T
  have hw := scale_atTop.const_div_atTop r
  have hq : Tendsto (fun T => w T * (Ncount T (2 * T):ℝ) / T) atTop (𝓝 r) := by
    have base := contour_scale_intensity.const_mul r
    rw [mul_one] at base
    apply base.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T ht
    rw [← signedRanks_eq, ranks_card_eq ht]
    simp only [w,div_eq_mul_inv,mul_inv_rev]
    ring
  obtain ⟨g,hg,hb⟩ := mean_block_uniform_linear
  have hd : Tendsto (fun T => mean T (w T) - w T * (Ncount T (2 * T):ℝ) / T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hg
    filter_upwards [hb,eventually_gt_atTop (2 * Real.pi), hw.eventually_lt_const zero_lt_one]
      with T ht hT h1
    rw [Real.norm_eq_abs]
    have h0 := div_nonneg hr (scale_pos hT).le
    exact (ht.2 _ h0 h1.le).trans (by simpa using mul_le_mul_of_nonneg_right h1.le ht.1)
  simpa only [sub_add_cancel,zero_add] using hd.add hq

/-- The two endpoint strips vanish for every fixed unfolded width. -/
theorem fixedWidth_endpoint {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => endpointTerm T (r / scale T)) atTop (𝓝 0) := by
  apply tendsto_of_seq_tendsto
  intro t ht
  apply endpointTerm_tendsto t (fun n => r / scale (t n)) ht
  filter_upwards [ht.eventually_gt_atTop (2 * Real.pi),
    ((scale_atTop.const_div_atTop r).comp ht).eventually_lt_const zero_lt_one] with n hn hw
  exact ⟨div_nonneg hr (scale_pos hn).le,hw.le⟩

/-- The fixed-width sine number variance under unit intensity. -/
def sineVariance (r : ℝ) := sineTriangle r + r - r ^ 2

/-- Exact variance-side observable, including the signed endpoint discrepancy. -/
def varianceTriangle (T r : ℝ) :=
  let h := r / scale T
  scale T * T * (variance T h + (mean T h) ^ 2 - mean T h - endpointTerm T h) /
    ((ranks T).card : ℝ)

theorem varianceTriangle_eq {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r) :
    varianceTriangle T r = triangle T r := by
  have he := variance_triangle_endpoints ht (div_nonneg hr (scale_pos ht).le)
  have hscale : scale T * (r / scale T) = r := by field_simp [(scale_pos ht).ne']
  rw [hscale] at he
  exact he.symm

/-- Exact arithmetic representation of the corrected number variance. -/
theorem varianceTriangle_eq_cutoffTwo {T r : ℝ} (ht : 2 * Real.pi < T) (hr : 0 ≤ r)
    (hne : (signedRanks T).Nonempty) :
    varianceTriangle T r = ∫ v : ℝ, (Ioc 0 r).indicator
      (fun z => truncatedIntervalMean 2 T (-(r - z)) (r - z) -
        cutoffTwoTail T (-(r - z)) (r - z)) v := by
  rw [varianceTriangle_eq ht hr,triangle_eq_integrated_contour ht r hne]

/-- At each positive fixed width, the observed-mean, physical variance limit
is equivalent to the normalized triangular comparison. -/
theorem fixedWidth_variance_iff {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => variance T (r / scale T)) atTop (𝓝 (sineVariance r)) ↔
      Tendsto (fun T => triangle T r) atTop (𝓝 (sineTriangle r)) := by
  have hm := fixedWidth_mean hr
  have he := fixedWidth_endpoint hr
  have hd := contour_scale_intensity
  have hi := hd.inv₀ one_ne_zero
  simp only [inv_one] at hi
  constructor
  · intro hv
    have hs := hi.mul (((hv.add (hm.pow 2)).sub hm).sub he)
    have hval : 1 * (sineVariance r + r ^ 2 - r - 0)=sineTriangle r := by unfold sineVariance; ring
    rw [hval] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T ht
    rw [← varianceTriangle_eq ht hr]
    dsimp only [varianceTriangle]
    rw [inv_div]
    ring
  · intro hf
    have hs := ((((hd.mul hf).add hm).sub (hm.pow 2)).add he)
    simp only [one_mul, add_zero] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty] with T ht hne
    rw [← varianceTriangle_eq ht hr]
    have hrk : (ranks T).Nonempty := signedRanks_eq T ▸ hne
    have hcard : ((ranks T).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hrk).ne'
    have ht0 : T ≠ 0 := by linarith [Real.pi_gt_three]
    dsimp only [varianceTriangle]
    field_simp [hcard, ht0, (scale_pos ht).ne']
    <;> ring

end RiemannResearch.Analysis.DyadicGapVarianceDuality
