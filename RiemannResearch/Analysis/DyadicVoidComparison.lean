import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SineOccupationPalm
import RiemannResearch.Analysis.OccupiedWindowPalm
import RiemannResearch.Analysis.GUEHermiteOrdinaryVoid
import RiemannResearch.Analysis.SineFredholmSurvival
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.RationalVoidDoubling
import RiemannResearch.Analysis.DyadicVoidStopLoss
import RiemannResearch.Analysis.SignedCoveragePalmLaw
import RiemannResearch.Analysis.SignedCoverageDensity
import RiemannResearch.Analysis.SinePalmCoverageLoss
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.AriasRodgersFirstGapDensity
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-width test for the first gap

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §5. The comparison uses the first Palm stop loss as its
model void. The comparison itself is an open arithmetic hypothesis.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.DyadicVoid
open ActualZeroOrdinate ThreePrimeFirstGap AriasRodgersSpacing DyadicFirstGapContour
open SinePalmGapBlockSieve SignedCoverageRanks MontgomeryPositiveGap
open ActualZeroCollisionCertificate PrimeCountingWindow

/-- Integrated survival, in terms of the existing mean shortfall. -/
def model (s : ℝ) := 1 - s + s*palmCoverageLoss s

def comparison := VoidDoubling.Lower (fun T q => voidAt T q) (fun q => model q)

theorem void_mem {T : ℝ} (ht : 0 < T) (s : ℝ) : voidAt T s ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg measureReal_nonneg ht.le, (div_le_one ht).mpr ?_⟩
  apply (measureReal_mono inter_subset_right (by simp [Real.volume_Ico])).trans
  rw [Real.volume_real_Ico_of_le (by linarith)]
  linarith

theorem limit_iff_loss {s : ℝ} (hs : 0 < s) :
    Tendsto (fun T => voidAt T s) atTop (𝓝 (model s)) ↔
      Tendsto (fun T => loss T s) atTop (𝓝 (palmCoverageLoss s)) := by
  have hb := boundary_limit hs.le
  have hl := last_limit hs
  constructor
  · intro h
    have hc := ((h.sub hb).div intensity_limit one_ne_zero)
    have he := (((hc.sub meanGap_tendsto_one).add_const s).div_const s).sub hl
    rw [show ((model s - 0) / 1 - 1 + s) / s - 0 = palmCoverageLoss s by
      unfold model; field_simp; ring] at he
    apply he.congr'
    filter_upwards [eventually_pos,eventually_gt_atTop (1:ℝ),
      intensity_limit.eventually_const_lt zero_lt_one] with T hd ht hi
    simp only [Pi.div_apply]
    rw [sub_sub_cancel, mul_div_cancel_right₀ _ hi.ne',call_eq ht hd hs]
    field_simp
    ring
  · intro h
    have hc := (meanGap_tendsto_one.sub_const s).add ((h.add hl).const_mul s)
    have he := hb.add (hc.mul intensity_limit)
    rw [add_zero, mul_one, zero_add] at he
    apply he.congr'
    filter_upwards [eventually_pos,eventually_gt_atTop (1:ℝ)] with T hd ht
    rw [← call_eq ht hd hs,sub_add_cancel]

theorem model_eq_fredholm {s : ℝ} (hs : 0 ≤ s) : model s = sineFredholmVoid s := by
  rcases hs.eq_or_lt with rfl | h
  · simp [model, sineFredholmVoid_zero]
  have he := sine_occupation_eq_model h
  rw [FixedRankContour.model_eq_coverage h] at he
  unfold model
  linarith

theorem model_eq {s : ℝ} (hs : 0 < s) :
    model s = ∫ x : ℝ, max (max x 0 - s) 0 ∂sineFirstGapLaw := by
  have hi : Integrable (fun x : ℝ => max x 0) sineFirstGapLaw := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans sineFirstGapLaw_mean_pos)
  have hj : Integrable (fun x : ℝ => max (s - max x 0) 0) sineFirstGapLaw := by
    apply (integrable_const (μ := (sineFirstGapLaw : Measure ℝ)) s).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
    filter_upwards with x
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (le_max_right _ _)) hs.le
  have hsub : Integrable (fun x : ℝ => max x 0 - s) sineFirstGapLaw :=
    hi.sub (integrable_const _)
  have he (x : ℝ) : max (max x 0 - s) 0 = max x 0 - s + max (s - max x 0) 0 := by
    cases le_total (max x 0) s with
    | inl h => rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
    | inr h => rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  simp_rw [he]
  rw [model,palmCoverageLoss_eq_expected_shortfall sineFirstGapLaw_cdf_nonneg hs,integral_div,
    integral_add hsub hj,integral_sub hi (integrable_const _),
    sineFirstGapLaw_mean_pos,integral_const,
    probReal_univ,one_smul,← mul_div_assoc,mul_div_cancel_left₀ _ hs.ne']

theorem model_wide (q : ℚ) (hq : 0 < q) :
    Tendsto (fun n : ℕ => model ((2^n*q : ℚ) : ℝ)) atTop (𝓝 0) := by
  let w := fun n : ℕ => ((2^n*q : ℚ) : ℝ)
  have hw : Tendsto w atTop atTop := by
    simp only [w,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
      (by exact_mod_cast hq)
  have hp (n) : 0 < w n := by unfold w; positivity
  exact (sineFredholmVoid_tendsto.comp hw).congr'
    (Eventually.of_forall fun n => (model_eq_fredholm (hp n).le).symm)

theorem model_thin (q : ℚ) (hq : 0 < q) :
    Tendsto (fun n : ℕ => model ((q/2^n : ℚ) : ℝ)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => ((q/2^n : ℚ) : ℝ)) atTop (𝓝 0) := by
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hn' : Tendsto (fun n : ℕ => ((q/2^n : ℚ) : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hn,
      (show ∀ᶠ n : ℕ in atTop, ((q/2^n : ℚ) : ℝ) ∈ Ioi (0:ℝ) from
      Eventually.of_forall fun n => by rw [mem_Ioi]; positivity)⟩
  simpa only [model,Function.comp_apply,sub_zero,zero_mul,add_zero] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub hn).add
      (hn.mul (palmCoverageLoss_tendsto_zero.comp hn'))

/-- The empirical law uses every occurrence and the next global label.
The target is constructed from the reduced Fredholm determinant. -/
theorem comparison_iff_first_gap :
    comparison ↔ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  rw [comparison,VoidDoubling.lower_iff _ model_wide model_thin,
    dyadic_sinePalm_iff_rationalCoverage zero_lt_one
      ActualZeroReciprocalConstant.cutoff_one_empty]
  · constructor
    · intro h r hr
      exact (limit_iff_loss hr).mp (h r (by exact_mod_cast hr))
    · intro h r hr
      have hp : 0 < (r:ℝ) := by exact_mod_cast hr
      exact (limit_iff_loss hp).mpr (h _ hp)
  · intro r _
    exact (eventually_gt_atTop (0:ℝ)).mono fun _ ht => void_mem ht r

/-- Exact arithmetic condition using the ordinary sine Fredholm determinant. -/
theorem fredholm_lower_iff_first_gap :
    VoidDoubling.Lower (fun T q => voidAt T q) (fun q => sineFredholmVoid q) ↔
      Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  rw [← comparison_iff_first_gap]
  unfold comparison VoidDoubling.Lower
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  simp only [model_eq_fredholm (by positivity : 0 ≤ (q : ℝ)),
    model_eq_fredholm (by positivity : 0 ≤ ((2*q : ℚ) : ℝ))]

theorem spread_le {T s : ℝ} (ht : 1 < T) (hd : 0 < Ncount T (2 * T)) (hs : 0 < s) :
    call T s - call T (2*s) ≤ s*(1-loss T s) := by
  have ord_mono : Monotone ordinate := fun i j hij =>
    (AriasRodgersHeight.ordinate_le_iff_count i _).mpr
      (hij.trans_lt ((AriasRodgersHeight.ordinate_le_iff_count j _).mp le_rfl))
  have hc : call T s + call T s ≤ meanGap T + call T (2*s) := by
    unfold call meanGap
    rw [← add_div,← add_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro j _
    have hnn : 0 ≤ gap T j := mul_nonneg (DyadicAnchoredSinePairs.scale_pos ht).le
      (sub_nonneg.mpr (ord_mono (Nat.le_succ j)))
    rcases le_total (gap T j) s with h|h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      linarith [le_max_right (gap T j - 2*s) 0]
    · rw [max_eq_left (sub_nonneg.mpr h)]
      linarith [le_max_left (gap T j - 2*s) 0]
  have hp : 0 ≤ last T s := (SignedCoverageTail.last_correction_bounds ht hs _).1
  linarith [call_eq ht hd hs, mul_nonneg hs.le hp]

/-- Even a sparse sequence of widths with asymptotically full relative
spread forces density one. No model process or moment bound is needed. -/
theorem density_of_relative_spread
    (h : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧
      ∀ᶠ T : ℝ in atTop, s*(1-ε) ≤ voidAt T s - voidAt T (2*s)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply simpleCriticalDensity_of_coverage_budget zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty
  intro ε he
  obtain ⟨s,hs,hh⟩ := h _ (half_pos he)
  have hlim := ((boundary_limit hs.le).sub (boundary_limit (s := 2*s) (by positivity))).add
    (intensity_limit.const_mul (s*(1-ε)))
  rw [sub_zero, zero_add, mul_one] at hlim
  have hlt : s*(1-ε) < s*(1-ε/2) :=
    mul_lt_mul_of_pos_left (by linarith) hs
  filter_upwards [hh, hlim.eventually_lt_const hlt, eventually_gt_atTop (1:ℝ), eventually_pos,
    intensity_limit.eventually_const_lt zero_lt_one] with T hT hb ht hd hi
  refine ⟨s / unfoldingScale T,div_pos hs (DyadicAnchoredSinePairs.scale_pos ht), ?_⟩
  change loss T s ≤ ε
  by_contra! hbad
  have hc := (spread_le ht hd hs).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hbad.le 1) hs.le)
  linarith only [hb,hT,mul_le_mul_of_nonneg_right hc hi.le]

/-- The two-width lower comparison already yields simple critical density
using just the small-width limit of the reduced Palm coverage loss. -/
theorem density_of_comparison (h : comparison) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  apply density_of_relative_spread
  intro ε he
  have hs := (Metric.tendsto_nhds.mp palmCoverageLoss_tendsto_zero (ε/4) (by positivity))
  obtain ⟨δ,hd,hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  change 0 < δ at hd
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (half_pos hd)
  have h₁ := hδ (show (q:ℝ) ∈ Ioo 0 δ from ⟨hq,by linarith⟩)
  have h₂ := hδ (show 2*(q:ℝ) ∈ Ioo 0 δ from ⟨by positivity,by linarith⟩)
  change dist (palmCoverageLoss _) _ < _ at h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_lt] at h₁ h₂
  refine ⟨q,hq,?_⟩
  filter_upwards [h q (by exact_mod_cast hq) ((q:ℝ)*ε/4) (by positivity)] with T ht
  simp only [Rat.cast_mul,Rat.cast_ofNat,model] at ht
  linarith only [ht,mul_lt_mul_of_pos_left h₁.1 hq,mul_lt_mul_of_pos_left h₂.2 hq]

end RiemannResearch.Analysis.DyadicVoid
