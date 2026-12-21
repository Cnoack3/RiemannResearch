import RiemannResearch.Analysis.DyadicPrimeDeterminantError
import RiemannResearch.Analysis.PrimeOnlyMovingDeterminants
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import RiemannResearch.Analysis.PrimeDeterminantIntegrated
import RiemannResearch.Analysis.SinePalmDilationModel
import RiemannResearch.Analysis.PalmDilation
import RiemannResearch.Analysis.SignedCoveragePalmLaw
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.DyadicVoidStopLoss
import RiemannResearch.Analysis.ParetoGapJoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single one-sided integral for the sine–Palm first-gap law

Source: the user's moving determinant question. The prime area converges
unconditionally. Its negative discrepancy from the model is the remaining
arithmetic question. All starts in (T, 2T] have their global successor.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.DyadicVoid
open PrimeDeterminantDilation PalmDilation SinePalmGapBlockSieve DyadicFirstGapContour

private theorem valid_empirical : ∀ᶠ T in atTop, Valid (dyadicLaw T) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_pos,
    dyadicLaw_mean.eventually_const_lt zero_lt_one] with T ht hn hm
  constructor
  · rw [SignedCoverageRanks.dyadic_uniform]
    refine ParetoGap.uniform_support (P := fun y : ℝ => 0 ≤ y) hn _ (fun j => ?_) measurableSet_Ici
    exact (le_max_right _ _).trans_eq (SignedCoverageRanks.gap_pos_part ht (Ncount 0 T + j))
  · by_contra h
    exact hm.ne' (integral_undef h)

private theorem valid_target : Valid sineFirstGapLaw := by
  constructor
  · apply ae_iff.mpr
    exact measure_mono_null (fun x hx => (lt_of_not_ge hx).le) sineFirstGapLaw_Iic_zero
  · by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans sineFirstGapLaw_mean)

def determinantRow (T : ℝ) := primeProfile T (dyadicLaw T)
def palmRow := weighted sineFirstGapLaw

def rowError (T : ℝ) :=
  ∫ q in Ioi (0 : ℝ), |determinantRow T q - weighted (dyadicLaw T) q|

def determinantArea (T : ℝ) := ∫ q in Ioi (0 : ℝ), determinantRow T q

def palmDeficit (T : ℝ) :=
  ∫ q in Ioi (0 : ℝ), max (palmRow q - determinantRow T q) 0

def palmDiscrepancy (T : ℝ) :=
  ∫ q in Ioi (0 : ℝ), |determinantRow T q - palmRow q|

private theorem row_integrable :
    ∀ᶠ T in atTop, IntegrableOn (determinantRow T) (Ioi 0) := by
  obtain ⟨_,_,h⟩ := integrated_error
  filter_upwards [h,valid_empirical] with T ht hm using (ht _ hm).1

private theorem model_integrable : IntegrableOn palmRow (Ioi 0) :=
  weighted_integrable valid_target.1 valid_target.2

theorem row_error_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, rowError T ≤ C / Real.log T := by
  obtain ⟨C,hC,h⟩ := integrated_error
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [h,valid_empirical,eventually_gt_atTop (1 : ℝ),
    dyadicLaw_mean.eventually_lt_const (by norm_num : (1 : ℝ)<2)] with T ht hm hT hb
  have hL := Real.log_pos hT
  apply (ht _ hm).2.trans
  exact (mul_le_mul_of_nonneg_left hb.le (by positivity : 0 ≤ C / Real.log T)).trans_eq (by ring)

private theorem row_error_limit : Tendsto rowError atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := row_error_rate
  exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    h (Real.tendsto_log_atTop.const_div_atTop C)

/-- The sum rule with an explicit error against the actual first moment. -/
theorem determinant_area_bound :
    ∀ᶠ T in atTop, |determinantArea T - (Real.pi^2 / 3) * (∫ y : ℝ, y ∂dyadicLaw T)| ≤
      rowError T := by
  filter_upwards [row_integrable,valid_empirical] with T ht hm
  rw [determinantArea, ← sum_rule hm.1 hm.2,
    ← integral_sub ht (weighted_integrable hm.1 hm.2), ← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs, rowError] using
    (norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun q => determinantRow T q - weighted (dyadicLaw T) q))

/-- The signed area agrees with the sine–Palm area without any spacing hypothesis. -/
theorem determinant_area_limit :
    Tendsto determinantArea atTop (𝓝 (Real.pi^2 / 3)) := by
  have he : Tendsto (fun T => determinantArea T -
      (Real.pi^2 / 3) * (∫ y : ℝ, y ∂dyadicLaw T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ row_error_limit
    simpa only [Real.norm_eq_abs] using determinant_area_bound
  have hh := he.add (dyadicLaw_mean.const_mul (Real.pi^2 / 3))
  rw [mul_one, zero_add] at hh
  apply hh.congr'
  filter_upwards with T
  exact sub_add_cancel _ _

/-- Preserve the sign of the area correction before passing to the limit. -/
theorem determinant_balance :
    ∀ᶠ T in atTop, palmDiscrepancy T =
      (determinantArea T - Real.pi^2 / 3) + 2 * palmDeficit T := by
  have hi : Integrable palmRow (volume.restrict (Ioi 0)) := model_integrable
  have he : (∫ q in Ioi (0 : ℝ), palmRow q) = Real.pi^2 / 3 := by
    rw [palmRow, sum_rule valid_target.1 valid_target.2, sineFirstGapLaw_mean, mul_one]
  filter_upwards [row_integrable] with T ht
  have hj : Integrable (determinantRow T) (volume.restrict (Ioi 0)) := ht
  have hk : Integrable (fun q => max (palmRow q - determinantRow T q) 0)
      (volume.restrict (Ioi 0)) := (hi.sub hj).sup (integrable_zero ℝ ℝ _)
  have hd : Integrable (fun q => determinantRow T q - palmRow q)
      (volume.restrict (Ioi 0)) := hj.sub hi
  rw [palmDiscrepancy, determinantArea, palmDeficit, ← he, ← integral_sub hj hi,
      ← integral_const_mul, ← integral_add hd (hk.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with q
  rcases le_total (determinantRow T q) (palmRow q) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem compare_distance :
    ∀ᶠ T in atTop, |palmDiscrepancy T - distance (dyadicLaw T) sineFirstGapLaw| ≤
      rowError T := by
  filter_upwards [row_integrable,valid_empirical] with T ht hm
  have hx : Integrable (determinantRow T) (volume.restrict (Ioi 0)) := ht
  have hy := weighted_integrable hm.1 hm.2
  have hz : Integrable palmRow (volume.restrict (Ioi 0)) := model_integrable
  let f := fun q => |determinantRow T q - palmRow q| -
    |weighted (dyadicLaw T) q - palmRow q|
  have he : palmDiscrepancy T - distance (dyadicLaw T) sineFirstGapLaw =
      ∫ q in Ioi (0 : ℝ), f q := (integral_sub (hx.sub hz).abs (hy.sub hz).abs).symm
  rw [he, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hx.sub hy).abs
  filter_upwards with q
  simp only [f, Pi.sub_apply]
  rw [Real.norm_eq_abs]
  exact (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

private theorem distance_iff :
    Tendsto (fun T => distance (dyadicLaw T) sineFirstGapLaw) atTop (𝓝 0) ↔
      Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  rw [← first_dilation_iff_gap]
  constructor
  · intro h r hr ε hε
    have hq : 0 < (r : ℝ) := by exact_mod_cast hr
    let δ := ε*(r:ℝ)/16
    have hd : 0 < δ := by unfold δ; positivity
    have hs : 8*δ/(r:ℝ) ≤ ε/2 := by
      rw [div_le_iff₀ hq]
      unfold δ
      exact le_of_eq (by ring)
    filter_upwards [valid_empirical, h.eventually_lt_const
      (show 0 < δ*(ε/2/((r:ℝ)+δ)^2) by positivity)] with T ht hb
    by_contra hn
    have he : ε ≤ |profile (dyadicLaw T) (r:ℝ) - profile sineFirstGapLaw (r:ℝ)| :=
      le_trans (by linarith only [hn]) (le_abs_self _)
    exact hb.not_ge (distance_lower ht valid_target hq hd hε hs he)
  · intro h
    apply h.integrated valid_empirical valid_target
    rw [sineFirstGapLaw_mean]
    exact dyadicLaw_mean

/-- All-dilation absolute agreement with the model is equivalent to the gap law. -/
theorem determinant_discrepancy_iff_gap :
    Tendsto palmDiscrepancy atTop (𝓝 0) ↔ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  have he : Tendsto (fun T => palmDiscrepancy T - distance (dyadicLaw T) sineFirstGapLaw)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ row_error_limit
    simpa only [Real.norm_eq_abs] using compare_distance
  rw [← distance_iff]
  constructor
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub he
  · intro h
    simpa only [sub_add_cancel, zero_add] using he.add h

/-- A single nonnegative quantity remains. No simplicity or GUE premise. -/
theorem prime_deficit_iff_gap :
    Tendsto palmDeficit atTop (𝓝 0) ↔ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  rw [← determinant_discrepancy_iff_gap]
  have ha := determinant_area_limit.sub_const (Real.pi^2 / 3)
  rw [sub_self] at ha
  constructor
  · intro h
    have hh := ha.add (h.const_mul 2)
    rw [mul_zero, add_zero] at hh
    exact hh.congr' (determinant_balance.mono fun _ ht => ht.symm)
  · intro h
    have hh := (h.sub ha).div_const 2
    rw [sub_zero, zero_div] at hh
    apply hh.congr'
    filter_upwards [determinant_balance] with T ht
    rw [ht]
    ring

/-!
# Turning common profile lower bounds into a prime deficit estimate

Source: Montgomery, The pair correlation of zeros of the zeta function,
Corollary 1 (6), motivates the common lower bound in PRIME_PALM_DEFICIT.md.
The three analytic overlap estimates in that note are explicit inputs to
the last theorem. The rational arithmetic and passage to the deficit are
checked here independently of their derivation.
-/

theorem determinantRow_nonneg {T : ℝ} (ht : 1 < T) (q : ℝ) :
    0 ≤ determinantRow T q := by
  apply div_nonneg _ (sq_nonneg _)
  apply integral_nonneg
  intro y
  have hx := MontgomeryPrimeTrace.primeOnly_two_point_nonneg ht (y * q)
  rw [DyadicPrimeSineGap.det_at_gap, Complex.ofReal_re] at hx
  exact hx

/-- A common lower bound after dividing by the squared dilation. The
threshold may depend on both the fixed dilation and the tolerance. -/
structure CommonLower (F : ℝ → ℝ) : Prop where
  integrable : IntegrableOn F (Ioi 0)
  nonneg : ∀ q, 0 < q → 0 ≤ F q
  model : ∀ q, 0 < q → F q ≤ palmRow q
  actual : ∀ q, 0 < q → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T in atTop, F q ≤ determinantRow T q + ε

theorem CommonLower.deficit_bound {F : ℝ → ℝ} (h : CommonLower F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T in atTop, palmDeficit T ≤ Real.pi^2 / 3 - (∫ q in Ioi (0 : ℝ), F q) + ε := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let r := fun T q => max (F q - determinantRow T q) 0
  have hi : Integrable F ν := h.integrable
  have hm : Integrable palmRow ν := model_integrable
  have hr (T : ℝ) (ht : Integrable (determinantRow T) ν) :
      Integrable (r T) ν := (hi.sub ht).sup (integrable_zero ℝ ℝ _)
  have hz : Tendsto (fun T => ∫ q, r T q ∂ν) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := ν) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence F
    · exact row_integrable.mono fun T ht => (hr T ht).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
      rw [Real.norm_of_nonneg (show 0 ≤ r T q from le_max_right _ _)]
      exact max_le (sub_le_self _ (determinantRow_nonneg ht q)) (h.nonneg q hq)
    · exact hi
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
    apply tendsto_order.mpr
    constructor
    · exact fun b hb => Eventually.of_forall fun T => hb.trans_le (le_max_right _ _)
    intro b hb
    filter_upwards [h.actual q hq _ (half_pos hb)] with T ht
    exact max_lt (by linarith only [ht,hb]) hb
  have heq : (∫ q, palmRow q ∂ν) = Real.pi^2 / 3 := by
    unfold ν palmRow
    rw [sum_rule valid_target.1 valid_target.2, sineFirstGapLaw_mean, mul_one]
  filter_upwards [row_integrable, hz.eventually_lt_const he] with T ht ht'
  have hj : Integrable (determinantRow T) ν := ht
  have hu : Integrable (fun q => max (palmRow q - determinantRow T q) 0) ν :=
    (hm.sub hj).sup (integrable_zero ℝ ℝ _)
  have hw : Integrable (fun q => palmRow q - F q) ν := hm.sub hi
  calc
    palmDeficit T ≤ ∫ q, (palmRow q - F q) + r T q ∂ν := by
      have hv : Integrable (fun q => palmRow q - F q + r T q) ν := hw.add (hr T ht)
      apply integral_mono_ae hu hv
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
      have hc := h.model q hq
      have h1 : F q - determinantRow T q ≤ r T q := le_max_left _ _
      have h2 : 0 ≤ r T q := le_max_right _ _
      exact max_le (by linarith) (by linarith)
    _ ≤ _ := by
      rw [integral_add hw (hr T ht), integral_sub hm hi, heq]
      exact add_le_add le_rfl ht'.le

/-- Rational certificate for the small, middle and large dilation areas.
The common lower bound and its area estimate remain hypotheses. -/
theorem deficit_lt_884_of_overlap {F : ℝ → ℝ} (h : CommonLower F)
    (harea : 10408160952220321 / 9808823144531250 + 271 / 500 + 42742465 / 53218458 ≤
      ∫ q in Ioi (0 : ℝ), F q) :
    ∀ᶠ T in atTop, palmDeficit T < 221 / 250 := by
  filter_upwards [h.deficit_bound (by norm_num : (0 : ℝ) < 1 / 10000)] with T ht
  have hπ : Real.pi ≤ 355 / 113 := by linarith only [Real.pi_lt_d20]
  have hs := pow_le_pow_left₀ Real.pi_pos.le hπ 2
  linarith only [ht, hs, harea]

open Lean in
run_cmd do
  for decl in [``row_error_rate,
               ``determinant_area_limit,
               ``determinant_balance,
               ``determinant_discrepancy_iff_gap,
               ``prime_deficit_iff_gap,
               ``CommonLower.deficit_bound,
               ``deficit_lt_884_of_overlap] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.DyadicVoid
