import RiemannResearch.Analysis.DyadicSeparatedWindows
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.DyadicGapContourVariance
import RiemannResearch.Analysis.OrdinateWindowVariance
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.MovingOrdinateSelbergRemainder
import RiemannResearch.Analysis.ActualZeroCollisionDensity
import RiemannResearch.Analysis.HighMomentTransfer
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.DyadicPrimeGapContourTail
import RiemannResearch.Analysis.DyadicPrimeGapEdgeDecomposition
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Complete
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fujii's bounded shifts and the separated-window upper bound

Arias de Reyna and Rodgers, https://arxiv.org/pdf/2311.13441#page=27,
Theorem 34 at k = 1, supplies the *statement* of the external second
moment input. We only need positive shifts at most one. Changes at zero
ordinates do not affect the integral. All scaling, centering, clipping
and sine comparisons below concern actual occurrence counts.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators Interval
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate OrdinateWindowVariance DyadicPrimeGapZeroMode MontgomeryPositiveGap
open ActualZeroCollisionCertificate ActualZeroDiscrepancy MovingOrdinateArc

/-- The path-argument moment from Theorem 34, restricted to positive
shifts at most one. A single constant suffices for the whole interval. -/
def FujiiDyadicSecondMoment : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, 0 < h → h ≤ 1 →
    (∫ t in T..2 * T, (contourArgument (t + h) - contourArgument t) ^ 2) / T ≤
      C * Real.log (3 + h * Real.log T)

/-- The second moment in the exact gamma-discrepancy convention. -/
def argumentSecond (T h : ℝ) :=
  (∫ t in T..2 * T, (discrepancy (t + h) - discrepancy t) ^ 2) / T

theorem argumentSecond_eq_contour {T h : ℝ} (ht : 1 ≤ T) (hh : 0 < h) :
    argumentSecond T h =
      (∫ t in T..2 * T, (contourArgument (t + h) - contourArgument t) ^ 2) / T := by
  unfold argumentSecond
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_goodHeight, ae_goodHeight_shift h] with t ha hb
  intro hm
  rw [uIoc_of_le (by linarith : T ≤ 2 * T)] at hm
  rw [contourArgument_sub (ht.trans hm.1.le) (by linarith) ha hb]

private theorem count_integrals {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (q : ℝ) :
    (∫ t in T..2 * T, (Ncount t (t + h) : ℝ)) / T = mean T h ∧
    (∫ t in T..2 * T, ((Ncount t (t + h) : ℝ) - q) ^ 2) / T =
      variance T h + (mean T h - q) ^ 2 := by
  have flip (f : ℝ → ℝ) :
      (∫ t in T..2 * T, f t) =
      ∫ v : ℝ, (Ioc 0 T).indicator (fun x => f (2 * T - x)) v := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht.le]
    simpa only [sub_zero, show 2 * T - T=T by ring] using
      (intervalIntegral.integral_comp_sub_left f (2 * T) (a := 0) (b := T)).symm
  constructor
  · rw [flip]
    rfl
  have hid : (Ioc 0 T).indicator
      (fun v => ((Ncount (2 * T - v) (2 * T - v + h) : ℝ) - q) ^ 2) =
      fun v => (count T h v - q * pulse 0 T v) ^ 2 := by
    funext v
    by_cases hv : v ∈ Ioc 0 T <;> simp [count, pulse, hv]
  rw [flip, hid]
  let s := labels T h
  let x := coord T h
  have hm : (∫ v : ℝ, windowCount s x T h v) = mean T h * T := by
    unfold mean
    simp_rw [count_eq_window ht.le hh]
    rw [div_mul_cancel₀ _ ht.ne']
  unfold variance
  simp_rw [count_eq_window ht.le hh]
  change (∫ v : ℝ, centeredCount s x T h q v ^ 2) / T =
    (∫ v : ℝ, centeredCount s x T h (mean T h) v ^ 2) / T + _
  rw [integral_centeredCount_sq, integral_centeredCount_sq, hm, max_eq_left ht.le]
  field_simp [ht.ne']
  ring

private theorem count_integrability {T h : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (q : ℝ) :
    IntervalIntegrable (fun t => (Ncount t (t + h) : ℝ)) volume T (2 * T) ∧
    IntervalIntegrable (fun t => ((Ncount t (t + h) : ℝ) - q) ^ 2) volume T (2 * T) := by
  let n := fun t : ℝ => (Ncount 0 (t + h) : ℝ) - (Ncount 0 t : ℝ)
  have hn : n =ᵐ[volume.restrict (uIoc T (2 * T))] fun t => (Ncount t (t + h) : ℝ) := by
    rw [uIoc_of_le (show T ≤ 2 * T by linarith)]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht'
    have e := congrArg ((↑) : ℕ → ℝ)
      (Ncount_add (a := 0) (b := t) (c := t + h) (by linarith [ht'.1]) (by linarith))
    push_cast at e
    dsimp [n]
    linarith only [e]
  have hmono : Monotone (fun t : ℝ => (Ncount 0 (t + h) : ℝ)) :=
    fun _ _ hst => count_monotone (by linarith)
  have hi : IntervalIntegrable n volume T (2 * T) :=
    hmono.intervalIntegrable.sub count_monotone.intervalIntegrable
  have hn2 := RiemannResearch.HighMomentTransfer.norm_sub_pow_intervalIntegrable
    hmono.measurable count_monotone.measurable T (2 * T) 2
    (count_shift_pow_intervalIntegrable h _ _ 2)
    (by simpa only [add_zero] using count_shift_pow_intervalIntegrable 0 T (2 * T) 2)
  have hq := RiemannResearch.HighMomentTransfer.norm_sub_pow_intervalIntegrable
    (show Measurable n from hmono.measurable.sub count_monotone.measurable)
    (show Measurable (fun _ : ℝ => q) from measurable_const) T (2 * T) 2 hn2
    intervalIntegrable_const
  simp only [Real.norm_eq_abs, sq_abs] at hq
  refine ⟨hi.congr_ae hn, hq.congr_ae ?_⟩
  filter_upwards [hn] with t he
  simp only [he]

/-- The exact gamma integral differs from its dyadic linearization by O(h),
also when the upper window endpoint lies above 2T. -/
theorem gamma_window_error :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T h t : ℝ}, 1 ≤ T → 0 ≤ h → h ≤ 1 →
      t ∈ Icc T (2 * T) → |(∫ u in t..t + h, mu u) - h * scale T| ≤ K * h := by
  obtain ⟨B, hB⟩ := gammaFacts.stirling
  let K := |B| + Real.log 3 / (2 * Real.pi)
  have hl : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨K, by unfold K; positivity, ?_⟩
  intro T h t ht hh h1 hmem
  have hp : 0 < T := zero_lt_one.trans_le ht
  have he (u : ℝ) (hu : u ∈ uIoc t (t + h)) : ‖mu u - scale T‖ ≤ K := by
    rw [uIoc_of_le (by linarith : t ≤ t + h)] at hu
    have hlu := hmem.1.trans hu.1.le
    have hgu := ht.trans hlu
    have hpu := hp.trans_le hlu
    have hb := hB u (by rwa [abs_of_pos hpu])
    rw [abs_of_pos hpu] at hb
    have hb' : |mu u - scale u| ≤ |B| := by
      rw [scale, show Real.log (u / (2 * Real.pi)) / (2 * Real.pi) =
        (1 / (2 * Real.pi)) * Real.log (u / (2 * Real.pi)) by ring]
      exact hb.trans ((div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        (div_le_self (abs_nonneg _) (one_le_pow₀ hgu)))
    have heq : scale u - scale T = (Real.log u - Real.log T) / (2 * Real.pi) := by
      unfold scale
      rw [Real.log_div hpu.ne' (by positivity), Real.log_div hp.ne' (by positivity)]
      ring
    have hu3 := Real.log_le_log hpu (show u ≤ 3 * T by linarith [hu.2, hmem.2])
    rw [Real.log_mul (by norm_num) hp.ne'] at hu3
    rw [Real.norm_eq_abs]
    refine (abs_sub_le (mu u) (scale u) (scale T)).trans (add_le_add hb' ?_)
    rw [heq, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.log_le_log hp hlu)) (by positivity))]
    exact div_le_div_of_nonneg_right (by linarith only [hu3]) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => mu u - scale T) (a := t) (b := t + h) (C := K) he
  rw [intervalIntegral.integral_sub ((RvM.mu_continuous gammaFacts).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg hh] at hi
  exact hi

private theorem square_compare {n q x e : ℝ} (hn : 0 ≤ n) (hq : 0 ≤ q)
    (he : |(n - q) - x| ≤ e) :
    |(n - q) ^ 2 - x ^ 2| ≤ 2 * e * (n + q) + e ^ 2 := by
  have h : |n - q| ≤ n + q := by rw [abs_le]; constructor <;> linarith
  rw [sq_sub_sq, abs_mul, mul_comm]
  have hs : |n - q + x| ≤ 2 * (n + q) + e := by
    rw [show n - q + x = 2 * (n - q) - (n - q - x) by ring]
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero, zero_sub, abs_neg]
    refine add_le_add ?_ he
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  nlinarith only [mul_le_mul he hs (abs_nonneg _) ((abs_nonneg _).trans he)]

/-- A finite comparison retaining the squared shift of center. The absolute
error uses the first moment, so no second-moment bound is needed for this step. -/
theorem variance_argument_error {T h q e : ℝ} (ht : 0 < T) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (he : ∀ t ∈ Icc T (2 * T), |(∫ u in t..t + h, mu u) - q| ≤ e) :
    |variance T h + (mean T h - q) ^ 2 - argumentSecond T h| ≤
      2 * e * (mean T h + q) + e ^ 2 := by
  let n := fun t => (Ncount t (t + h) : ℝ)
  let x := fun t => discrepancy (t + h) - discrepancy t
  let f := fun t => (n t - q) ^ 2 - (x t) ^ 2
  let g := fun t => 2 * e * (n t + q) + e ^ 2
  have hT : T ≤ 2 * T := by linarith
  obtain ⟨hi, hj⟩ := count_integrability ht hh q
  have hx : IntervalIntegrable (fun t => (x t) ^ 2) volume T (2 * T) := by
    simpa only [x, Real.norm_eq_abs, sq_abs] using
      discrepancy_increment_pow_intervalIntegrable h T (2 * T) 2
  have hf : IntervalIntegrable f volume T (2 * T) := hj.sub hx
  have hg : IntervalIntegrable g volume T (2 * T) :=
    ((hi.add intervalIntegrable_const).const_mul _).add intervalIntegrable_const
  have hpt (t : ℝ) (hmem : t ∈ Icc T (2 * T)) : |f t| ≤ g t := by
    apply square_compare (Nat.cast_nonneg _) hq
    dsimp only [n, x]
    rw [discrepancy_increment (ht.le.trans hmem.1) hh,
      show (Ncount t (t + h) : ℝ) - q - ((Ncount t (t + h) : ℝ) - ∫ u in t..t + h, mu u) =
      (∫ u in t..t + h, mu u) - q by ring]
    exact he t hmem
  have hab : |∫ t in T..2 * T, f t| ≤ ∫ t in T..2 * T, g t := by
    rw [abs_le]
    constructor
    · rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on hT hg.neg hf fun t ht' => (abs_le.mp (hpt t ht')).1
    · exact intervalIntegral.integral_mono_on hT hf hg fun t ht' => (abs_le.mp (hpt t ht')).2
  obtain ⟨hm, hv⟩ := count_integrals ht hh q
  have hleft : (∫ t in T..2 * T, f t) / T =
      variance T h + (mean T h - q) ^ 2 - argumentSecond T h := by
    unfold f
    rw [intervalIntegral.integral_sub hj hx, sub_div, ← hv]
    rfl
  have hright : (∫ t in T..2 * T, g t) / T = 2 * e * (mean T h + q) + e ^ 2 := by
    unfold g
    rw [intervalIntegral.integral_add ((hi.add intervalIntegrable_const).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, ← hm]
    field_simp [ht.ne']
    ring
  rw [← hleft, ← hright, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right hab ht.le

/-- Unconditional fixed-width equivalence up to an additive error tending to
zero, even without knowing that either second moment stays bounded. -/
theorem variance_sub_argumentSecond_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => variance T (q / scale T) - argumentSecond T (q / scale T))
      atTop (𝓝 0) := by
  obtain ⟨K, _, hk⟩ := gamma_window_error
  let w := fun T => q / scale T
  let m := fun T => mean T (w T)
  have hm : Tendsto m atTop (𝓝 q) := fixedWidth_mean hq
  have hw : Tendsto w atTop (𝓝 0) := scale_atTop.const_div_atTop q
  have he := hw.const_mul K
  have hi : Tendsto (fun T => variance T (w T) + (m T - q) ^ 2 - argumentSecond T (w T))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto
      (fun T => 2 * (K * w T) * (m T + q) + (K * w T) ^ 2) atTop (𝓝 0) by
      simpa using ((he.const_mul 2).mul (hm.add_const q)).add (he.pow 2))
    filter_upwards [eventually_gt_atTop (2 * Real.pi), hw.eventually_le_const zero_lt_one]
      with T ht h1
    have h0 := div_nonneg hq (scale_pos ht).le
    rw [Real.norm_eq_abs]
    apply variance_argument_error (by linarith [Real.pi_gt_three]) h0 hq
    intro t hmem
    have h := hk (by linarith [Real.pi_gt_three] : 1 ≤ T) h0 h1 hmem
    rwa [div_mul_cancel₀ q (scale_pos ht).ne'] at h
  have ha := hi.sub ((hm.sub_const q).pow 2)
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0)] at ha
  apply ha.congr
  intro T
  dsimp only [w, m]
  ring

/-- Keep the exact label intensity on the left. There is no boundedness
assumption on the second moment in this identity or its limit. -/
theorem scaled_triangle_error_eq {T q : ℝ} (ht : 2 * Real.pi < T) (hq : 0 ≤ q)
    (hn : (signedRanks T).Nonempty) :
    let w := q / scale T
    let d := ((ranks T).card : ℝ) / (T * scale T)
    d * triangle T q - sineTriangle q - (argumentSecond T w - sineVariance q) =
      (variance T w - argumentSecond T w) + (mean T w ^ 2 - q ^ 2) -
      (mean T w - q) - endpointTerm T w := by
  dsimp only [sineVariance]
  rw [variance_eq_scaled_triangle ht hq hn]
  ring

theorem scaled_triangle_sub_argument_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => ((ranks T).card : ℝ) / (T * scale T) * triangle T q -
      sineTriangle q - (argumentSecond T (q / scale T) - sineVariance q)) atTop (𝓝 0) := by
  have hm := fixedWidth_mean hq
  have ha := (((variance_sub_argumentSecond_tendsto hq).add
    ((hm.pow 2).sub_const (q ^ 2))).sub (hm.sub_const q)).sub (fixedWidth_endpoint hq)
  simp only [sub_self, add_zero] at ha
  apply ha.congr'
  filter_upwards [eventually_gt_atTop (2 * Real.pi), eventually_anchor_nonempty] with T ht hn
  exact (scaled_triangle_error_eq ht hq hn).symm

/-- An eventual upper estimate with a converging right-hand side transfers
with arbitrary slack. In particular the sine variance can be subtracted. -/
theorem triangle_error_of_argument_upper {q b : ℝ} (hq : 0 ≤ q) {g : ℝ → ℝ}
    (hg : Tendsto g atTop (𝓝 b))
    (hu : ∀ᶠ T in atTop, argumentSecond T (q / scale T) ≤ g T)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, triangle T q - sineTriangle q ≤ b - sineVariance q + ε := by
  have H := ((((scaled_triangle_sub_argument_tendsto hq).add_const (sineTriangle q)).add
    (hg.sub_const (sineVariance q))).div contour_scale_intensity one_ne_zero).sub_const
      (sineTriangle q)
  have hl : 0 + sineTriangle q + (b - sineVariance q) / 1 - sineTriangle q <
      b - sineVariance q + ε := by linarith
  simp only [div_one] at H hl
  filter_upwards [hu, H.eventually_lt_const hl, contour_scale_intensity.eventually_const_lt
    zero_lt_one] with T hT h ht
  apply le_trans _ h.le
  apply sub_le_sub_right
  apply (le_div_iff₀ ht).mpr
  linarith only [hT]

/-- The sine variance is nonnegative by the half-line mass of sinc squared.
The factorial triangle itself is nonnegative by monotonicity of the gap mass. -/
theorem sineTriangle_bounds {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ sineTriangle q ∧ q ^ 2 - q ≤ sineTriangle q := by
  constructor
  · apply intervalIntegral.integral_nonneg hq
    intro u hu
    have h := sineGapMass_mono hu.1
    rw [show sineGapMass 0 = 0 by simp [sineGapMass] ] at h
    exact mul_nonneg (by norm_num) h
  · have hi : Continuous (fun u : ℝ => 2 * u - 1) := by fun_prop
    have hc : Continuous (fun u : ℝ => 1 - Real.sinc (Real.pi * u) ^ 2) := by fun_prop
    have hm : Continuous sineGapMass :=
      intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
    calc
      _ = ∫ u in (0 : ℝ)..q, 2 * u - 1 := by
        rw [intervalIntegral.integral_sub
          ((show Continuous (fun u : ℝ => 2 * u) by fun_prop).intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hq (hi.intervalIntegrable _ _)
          ((show Continuous (fun u : ℝ => 2 * sineGapMass u) from
            continuous_const.mul hm).intervalIntegrable _ _)
        intro u hu
        linarith only [sineGapMass_lower hu.1]

/-- A finite comparison with the unit triangle, even for repeated heights. -/
theorem triangle_le_mul_unit (T : ℝ) {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) :
    triangle T q ≤ q * triangle T 1 := by
  unfold triangle
  rw [← mul_div_assoc]
  simp only [Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h (d : ℝ) (hd : 0 ≤ d) : tent q d ≤ q * tent 1 d := by
    unfold tent
    refine max_le ?_ (mul_nonneg hq (le_max_right _ _))
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right h1 hd] : q - d ≤ q * (1 - d))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
  exact h _ (abs_nonneg _)

theorem width_log_tendsto (q : ℝ) :
    Tendsto (fun T => (q / scale T) * Real.log T) atTop (𝓝 (2 * Real.pi * q)) := by
  have hi := (scale_ratio_one.inv₀ one_ne_zero).const_mul (2 * Real.pi * q)
  rw [inv_one, mul_one] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (2 * Real.pi)] with T ht
  have hs := (scale_pos ht).ne'
  unfold unfoldingScale
  rw [inv_div]
  field_simp [hs, Real.pi_ne_zero]

/-- No loss of the leading constant. The height threshold may depend on
the real radius and the slack. -/
theorem fujii_triangle_upper (hf : FujiiDyadicSecondMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      triangle T q - sineTriangle q ≤
        C * Real.log (3 + 2 * Real.pi * q) - sineVariance q + ε := by
  obtain ⟨C, hC, hb⟩ := hf
  refine ⟨C, hC, ?_⟩
  intro q hq ε hε
  have hg := (((width_log_tendsto q).const_add 3).log (by positivity)).const_mul C
  refine triangle_error_of_argument_upper hq.le hg ?_ hε
  filter_upwards [hb, eventually_gt_atTop (2 * Real.pi),
    (scale_atTop.const_div_atTop q).eventually_le_const zero_lt_one] with T ht hT hh
  have hw := div_pos hq (scale_pos hT)
  rw [argumentSecond_eq_contour (by linarith [Real.pi_gt_three]) hw]
  exact ht _ hw hh

/-- A common logarithmic envelope, with fixed real radii. -/
def TriangleLogUpper : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 1 ≤ q → ∀ᶠ T in atTop,
    triangle T q - sineTriangle q ≤ K * Real.log (3 + q)

private theorem log_ge_one {q : ℝ} (hq : 1 ≤ q) : 1 ≤ Real.log (3 + q) :=
  (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))

theorem triangleLogUpper_of_fujii (hf : FujiiDyadicSecondMoment) : TriangleLogUpper := by
  obtain ⟨C, hC, h⟩ := fujii_triangle_upper hf
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro q hq
  have hp := zero_lt_one.trans_le hq
  have hu : Real.log (3 + 2 * Real.pi * q) ≤ 2 * Real.log (3 + q) := by
    have hi := Real.log_le_log (by positivity : 0 < 3 + 2 * Real.pi * q)
      (show 3 + 2 * Real.pi * q ≤ (3 + q) ^ 2 by
        nlinarith only [sq_nonneg (q - 1), mul_le_mul_of_nonneg_right Real.pi_lt_four.le hp.le])
    simpa only [Real.log_pow, Nat.cast_ofNat] using hi
  have hv : 0 ≤ sineVariance q := by
    unfold sineVariance
    linarith only [(sineTriangle_bounds hp.le).2]
  filter_upwards [h q hp 1 zero_lt_one] with T hT
  linarith only [hT, mul_le_mul_of_nonneg_left hu hC, hv, log_ge_one hq]

/-- One eventual height threshold works simultaneously for every real
radius between zero and one. -/
theorem TriangleLogUpper.unit_bound (hf : TriangleLogUpper) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      triangle T q - sineTriangle q ≤ B * q := by
  obtain ⟨K, hK, h⟩ := hf
  have hl := log_ge_one (q := 1) le_rfl
  refine ⟨1 + K * Real.log (3 + 1), by have := mul_nonneg hK (zero_le_one.trans hl); linarith, ?_⟩
  filter_upwards [h 1 le_rfl] with T ht
  have h1 : triangle T 1 ≤ 1 + K * Real.log (3 + 1) := by
    linarith only [ht, sineTriangle_half_lt_poisson zero_lt_one]
  intro q hq hq1
  exact (sub_le_self _ (sineTriangle_bounds hq).1).trans
    ((triangle_le_mul_unit T hq hq1).trans ((mul_le_mul_of_nonneg_left h1 hq).trans_eq
      (mul_comm _ _)))

private theorem log_le_twice_sqrt {q : ℝ} (hq : 1 ≤ q) :
    Real.log (3 + q) ≤ 2 * Real.sqrt q := by
  have hp := zero_lt_one.trans_le hq
  have h := Real.log_le_log (by positivity : 0 < 3 + q)
    (show 3 + q ≤ 2 ^ 2 * (Real.sqrt q) ^ 2 by rw [Real.sq_sqrt hp.le]; linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)]

theorem TriangleLogUpper.sqrt_upper (hf : TriangleLogUpper) : TriangleSqrtUpper := by
  obtain ⟨B, hB, hb⟩ := hf.unit_bound
  obtain ⟨K, hK, hk⟩ := hf
  refine ⟨max B (2 * K), le_max_of_le_left hB, ?_⟩
  intro q hq
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  rcases le_total (q : ℝ) 1 with h | h
  · have hs : (q : ℝ) ≤ Real.sqrt q := (Real.le_sqrt hp.le (by positivity)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left h hp.le])
    filter_upwards [hb] with T ht
    exact (ht _ hp.le h).trans (mul_le_mul (le_max_left _ _) hs hp.le
      (le_max_of_le_left hB))
  · filter_upwards [hk _ h] with T ht
    exact (ht.trans (mul_le_mul_of_nonneg_left (log_le_twice_sqrt h) hK)).trans
      ((show K * (2 * Real.sqrt q) = 2 * K * Real.sqrt q by ring).trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))

theorem triangleSqrtUpper_of_fujii (hf : FujiiDyadicSecondMoment) : TriangleSqrtUpper :=
  (triangleLogUpper_of_fujii hf).sqrt_upper

/-- With the published moment estimate supplied, the only research input
is the one-sided comparison for separated windows. -/
theorem pcc_and_density_one_of_separated_fujii (hf : FujiiDyadicSecondMoment)
    (h : SeparatedWindowLower) :
    PositiveGapPCC ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) :=
  pcc_and_density_one_of_separated h (triangleSqrtUpper_of_fujii hf)

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.variance_sub_argumentSecond_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms variance_sub_argumentSecond_tendsto

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.fujii_triangle_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fujii_triangle_upper

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.triangleSqrtUpper_of_fujii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangleSqrtUpper_of_fujii

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.pcc_and_density_one_of_separated_fujii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_and_density_one_of_separated_fujii

end RiemannResearch.Analysis.DyadicGapVarianceDuality
