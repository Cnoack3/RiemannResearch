/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SineMarginalContour
import RiemannResearch.Analysis.ScalarSuccessorRecovery
import RiemannResearch.Analysis.DyadicVoidComparison
import RiemannResearch.Analysis.DyadicVoidStopLoss
import RiemannResearch.Analysis.RationalVoidDoubling
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.ProjectedGapIdentifiability
import RiemannResearch.Analysis.HarmonicSuccessorModes
import RiemannResearch.Analysis.PrimeDeterminantGapModes
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.RH.ParetoPalmModes
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed short bands of the signed first-gap contour

Source: the user’s proposed Mellin contour comparison and the triangle
formula in ParetoPalmModes. Restricting to a finite positive band still
recovers all scalar negative modes.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open SinePalmGapBlockSieve
open Set DyadicFirstGapContour SinePalmFirstGapContour
open ZeroOrdinate (phase)
open RiemannResearch.RH.Pareto.ResidueMellin (mode mode_triangle)
open InfiniteDyadicPrimePath (count count_atTop)

/-- Clamping outside the integration interval keeps this weight globally bounded. -/
private def tent (u : ℝ) := 2 * (1 - max 0 (min 1 u))

private theorem tent_bound (u : ℝ) : |tent u| ≤ 2 := by
  have h : max (0:ℝ) (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold tent
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h))]
  linarith only [le_max_left (0:ℝ) (min 1 u)]

def triangleValue (b : ℝ) (k : ℤ) (F : ℝ → ℂ) (u : ℝ) :=
  tent u * (phase (-2*Real.pi*k) u * F (2*Real.pi*b*u)).re

private def integrand (b : ℝ) (k : ℤ) (u y : ℝ) :=
  tent u * Real.cos ((2*Real.pi*(b*y)-2*Real.pi*k)*u)

private theorem integrand_bound (b : ℝ) (k : ℤ) (u y : ℝ) :
    ‖integrand b k u y‖ ≤ 2 := by
  rw [Real.norm_eq_abs,integrand,abs_mul]
  exact (mul_le_mul (tent_bound u) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq
    (mul_one _)

private theorem triangle_row (b : ℝ) (k : ℤ) (R : ProbabilityMeasure ℝ) (u : ℝ) :
    triangleValue b k (charFun (R : Measure ℝ)) u = ∫ y, integrand b k u y ∂R := by
  let c := phase (-2*Real.pi*k) u
  let t := 2*Real.pi*b*u
  have he : charFun (R : Measure ℝ) t = ∫ y, phase t y ∂R := by
    rw [charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with y
    simp only [phase, Complex.ofReal_mul]
  have hi : Integrable (fun y => c * phase t y) (R : Measure ℝ) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (show Continuous (fun y => c * phase t y) by
      unfold phase; fun_prop).aestronglyMeasurable 1
    exact ae_of_all _ fun y => by simp [c]
  change tent u * (c * charFun (R : Measure ℝ) t).re = _
  have hj : (∫ a, c * phase t a ∂R).re = ∫ a, (c * phase t a).re ∂R :=
    (Complex.reCLM.integral_comp_comm hi).symm
  rw [he,← integral_const_mul,hj,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hh : c * phase t y = phase 1 ((2*Real.pi*(b*y)-2*Real.pi*k)*u) := by
    unfold c t phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hh,phase,one_mul,Complex.exp_ofReal_mul_I_re,integrand]

theorem triangle_formula (b : ℝ) (k : ℤ) (R : ProbabilityMeasure ℝ) :
    IntegrableOn (triangleValue b k (charFun (R : Measure ℝ))) (Ioc 0 1) ∧
    (∫ u in Ioc (0:ℝ) 1, triangleValue b k (charFun (R : Measure ℝ)) u) = scalarMode b R k := by
  have hi : Integrable (Function.uncurry (integrand b k))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (R : Measure ℝ)) := by
    apply memLp_one_iff_integrable.mp
    have hc : Continuous (Function.uncurry (integrand b k)) := by
      unfold Function.uncurry integrand tent
      fun_prop
    exact MemLp.of_bound hc.aestronglyMeasurable 2
      (ae_of_all _ fun z => integrand_bound b k z.1 z.2)
  rw [show triangleValue b k (charFun (R : Measure ℝ)) =
    (fun u => ∫ y, integrand b k u y ∂R) from funext (triangle_row b k R)]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,scalarMode]
  apply integral_congr_ae
  filter_upwards with y
  rw [mode_triangle]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  simp only [integrand,tent,min_eq_right hu.2,max_eq_right hu.1.le]

theorem scalar_of_band {b : ℝ} (hb : 0 < b) (R : ProbabilityMeasure ℝ)
    (h : ∀ ξ ∈ Ioc (0 : ℝ) (2 * Real.pi * b),
      Tendsto (fun T => charFun (dyadicLaw T : Measure ℝ) ξ) atTop
        (𝓝 (charFun (R : Measure ℝ) ξ))) (k : ℤ) :
    Tendsto (fun T => scalarMode b (dyadicLaw T) k) atTop (𝓝 (scalarMode b R k)) := by
  simp_rw [← (triangle_formula b k _).2]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
  · exact Eventually.of_forall fun T => (triangle_formula b k (dyadicLaw T)).1.aestronglyMeasurable
  · apply Eventually.of_forall
    intro T
    apply ae_of_all
    intro u
    rw [triangle_row]
    exact norm_integral_le_of_norm_le_const (by
      exact ae_of_all _ (integrand_bound b k u)) |>.trans_eq (by simp)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    have hx := h (2*Real.pi*b*u) ⟨mul_pos (by positivity) hu.1,
      mul_le_of_le_one_right (by positivity) hu.2⟩
    exact ((Complex.continuous_re.tendsto _).comp
      (hx.const_mul (phase (-2*Real.pi*k) u))).const_mul (tent u)

/-- Exact Pareto–Mellin triangular smoothing of the full signed contour. -/
theorem mode_contour {T : ℝ} (ht : 1 < T) (hn : 0 < count T) (b : ℝ) (k : ℤ) :
    scalarMode b (dyadicLaw T) k =
      ∫ u in Ioc (0:ℝ) 1, triangleValue b k
        (fun ξ => contourIntegral T ξ (8 * MontgomeryPositiveGap.unfoldingScale T)) u := by
  rw [← (triangle_formula b k (dyadicLaw T)).2]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  rw [triangleValue,dyadicLaw_charFun (zero_lt_one.trans ht).le hn,
    spectrum_eq_full_contour ht hn,triangleValue]

/-- Pass from the screened signed test to the characteristic function at
one fixed frequency. The cutoff can depend on that frequency. -/
theorem characteristic_of_signed
    (ξ : ℝ) {R : ℝ → ℝ} (hR : Tendsto R atTop atTop)
    (hs : Tendsto (fun T => signedFredholmDifference T ξ (R T)) atTop (𝓝 0)) :
    Tendsto (fun T => charFun (dyadicLaw T : Measure ℝ) ξ) atTop
      (𝓝 (charFun (sineFirstGapLaw : Measure ℝ) ξ)) := by
  have he : Tendsto (fun T => charFun (dyadicLaw T : Measure ℝ) ξ -
      contourIntegral T ξ (R T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((meanGap_tendsto_one.const_mul 2).div_atTop hR)
    filter_upwards [eventually_gt_atTop (1:ℝ),hR.eventually_gt_atTop 0,
      count_atTop.eventually_gt_atTop 0] with T ht hr hc
    rw [dyadicLaw_charFun (zero_lt_one.trans ht).le hc]
    exact contourIntegral_error ht hr hc ξ
  simp_rw [signedFredholmDifference_eq] at hs
  simpa only [sub_add_cancel,zero_add] using
    he.add (hs.add (canonical_tendsto ξ R hR))

theorem extend_rational {B : ℝ} (Q : ProbabilityMeasure ℝ)
    (h : ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < B →
      Tendsto (fun T => charFun (dyadicLaw T : Measure ℝ) (q:ℝ)) atTop
        (𝓝 (charFun (Q : Measure ℝ) (q:ℝ)))) :
    ∀ ξ ∈ Ioc (0:ℝ) B, Tendsto (fun T => charFun (dyadicLaw T : Measure ℝ) ξ) atTop
      (𝓝 (charFun (Q : Measure ℝ) ξ)) := by
  intro ξ hξ
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hd'⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (charFun (Q : Measure ℝ)) ξ from continuous_charFun.continuousAt)
    (ε/3) (by positivity)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hξ.1 (sub_lt_self ξ
    (by positivity : 0 < min δ (ε/6))))
  obtain ⟨h0,h1⟩ := max_lt_iff.mp hq
  have hqδ : ξ - (q:ℝ) < min δ (ε/6) := by linarith only [h1]
  have hδ := hd' (x := (q:ℝ)) (by
    rw [Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr hq')]
    exact hqδ.trans_le (min_le_left _ _))
  filter_upwards [eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0,
    meanGap_tendsto_one.eventually_lt_const (by norm_num : (1:ℝ)<2),
    (Metric.tendsto_nhds.mp (h q h0 (hq'.trans_le hξ.2)) (ε/3) (by positivity))]
    with T ht hc hm hqT
  have hh : dist (charFun (dyadicLaw T : Measure ℝ) ξ)
      (charFun (dyadicLaw T : Measure ℝ) (q:ℝ)) < ε/3 := by
    rw [dist_eq_norm,dyadicLaw_charFun (zero_lt_one.trans ht).le hc,
      dyadicLaw_charFun (zero_lt_one.trans ht).le hc]
    apply (spectrum_lipschitz ht ξ q).trans_lt
    rw [abs_of_pos (sub_pos.mpr hq')]
    have hv := mul_lt_mul_of_pos_left hm (sub_pos.mpr hq')
    linarith only [hv,hqδ.trans_le (min_le_right _ _)]
  exact (dist_triangle _ (charFun (dyadicLaw T : Measure ℝ) (q:ℝ)) _).trans_lt
    ((add_lt_add hh ((dist_triangle _ (charFun (Q : Measure ℝ) (q:ℝ)) _).trans_lt
      (add_lt_add hqT hδ))).trans_eq (by ring))

/-- An arbitrarily short band, rational frequencies only, and one freely
chosen diverging cutoff for each test. -/
def ShortSigned (B : ℝ) : Prop :=
  ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < B →
    ∃ R : ℝ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun T => signedFredholmDifference T (q:ℝ) (R T)) atTop (𝓝 0)

theorem short_iff_sinePalm {B : ℝ} (hB : 0 < B) :
    ShortSigned B ↔ Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  constructor
  · intro h
    let b := B / (2*Real.pi)
    have hb : 0 < b := by unfold b; positivity
    have hf := extend_rational (B := B) sineFirstGapLaw (by
      intro q hq hq'
      obtain ⟨R,hR,hs⟩ := h q hq hq'
      exact characteristic_of_signed _ hR hs)
    rw [show B = 2*Real.pi*b by unfold b; field_simp [Real.pi_ne_zero]] at hf
    apply (first_negative_iff (f := primeProbe b) hb
      (fun r k => prime_limit b r k)).mp
    intro m _
    have hu := prime_limit b (fun _ : Fin 1 => 0) (fun _ => -(m:ℤ))
    simp only [scalar_marginal,averages,Fin.prod_univ_one] at hu
    simpa only [firstTest,sub_add_cancel,zero_add] using
      hu.add (scalar_of_band hb _ hf (-(m:ℤ)))
  · intro h q _ _
    exact ⟨id,tendsto_id,(canonical_iff_signed id tendsto_id).mp h _⟩

theorem projected_iff_short {n : ℕ} (hn : 0 < n) {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    FirstNegative b (projectedProbe n b) sineFirstGapLaw ↔ ShortSigned B :=
  (projected_iff_sinePalm hn hb).trans (short_iff_sinePalm hB).symm

/-- The same scalar criterion expressed through the ordinary (unconditioned)
sine determinant. Taking the difference at q and 2q permits cancellation. -/
theorem projected_iff_two_width {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    FirstNegative b (projectedProbe n b) sineFirstGapLaw ↔
    VoidDoubling.Lower (fun T q => DyadicVoid.voidAt T q)
      (fun q => PrimeCountingWindow.sineFredholmVoid q) :=
  (projected_iff_sinePalm hn hb).trans DyadicVoid.fredholm_lower_iff_first_gap.symm

/-- One explicit critical power per rational, with no choice of rounding scheme. -/
def powerOrder (q : ℚ) (T : ℝ) := round ((q:ℝ) / (2*Real.pi) * (Real.log T)^2)

theorem powerOrder_limit (q : ℚ) :
    Tendsto (fun T : ℝ => (powerOrder q T : ℝ) / (Real.log T)^2) atTop
      (𝓝 ((q:ℝ)/(2*Real.pi))) := by
  have hx := Real.tendsto_log_atTop
  have hu : Tendsto (fun T => (Real.log T)^2) atTop atTop := by
    simpa only [sq] using hx.atTop_mul_atTop₀ hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (hu.const_div_atTop (1/2))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hp : 0 < (Real.log T)^2 := pow_pos (Real.log_pos ht) _
  have he := div_le_div_of_nonneg_right
    (abs_sub_round ((q:ℝ) / (2*Real.pi) * (Real.log T)^2)) hp.le
  rw [Real.norm_eq_abs,abs_sub_comm,powerOrder]
  have eq : (q:ℝ) / (2*Real.pi) - (round ((q:ℝ) / (2*Real.pi) * (Real.log T)^2) : ℝ) /
      (Real.log T)^2 =
      ((q:ℝ) / (2*Real.pi) * (Real.log T)^2 -
        (round ((q:ℝ) / (2*Real.pi) * (Real.log T)^2) : ℝ)) / (Real.log T)^2 := by
    rw [sub_div,mul_div_cancel_right₀ _ hp.ne']
  rw [eq,abs_div,abs_of_pos hp]
  exact he

/-- Prescribed powers of the chronological phase ratio suffice. Only a
short positive rational band is needed, even to infer the full law. -/
theorem powers_iff_sinePalm {B : ℝ} (hB : 0 < B) :
    (∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < B →
      Tendsto (fun T => powerAverage T (powerOrder q T)) atTop
        (𝓝 (charFun (sineFirstGapLaw : Measure ℝ) (q:ℝ)))) ↔
    Tendsto dyadicLaw atTop (𝓝 sineFirstGapLaw) := by
  constructor
  · intro h
    apply (short_iff_sinePalm hB).mp
    intro q hq hq'
    refine ⟨id,tendsto_id,?_⟩
    have hc := (criticalPower_tendsto_iff_contour (powerOrder q) id _
      (powerOrder_limit q) tendsto_id).mp (h q hq hq')
    simp_rw [signedFredholmDifference_eq]
    simpa only [sub_self] using hc.sub (canonical_tendsto q id tendsto_id)
  · intro h q _ _
    apply (criticalPower_tendsto_iff_contour (powerOrder q) id _
      (powerOrder_limit q) tendsto_id).mpr
    exact (dyadicLaw_tendsto_iff_contour _ id tendsto_id).mp h _

/--
info: 'RiemannResearch.Analysis.HarmonicGap.projected_iff_two_width'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projected_iff_two_width

/--
info: 'RiemannResearch.Analysis.HarmonicGap.powerOrder_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms powerOrder_limit

/--
info: 'RiemannResearch.Analysis.HarmonicGap.powers_iff_sinePalm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms powers_iff_sinePalm

/--
info: 'RiemannResearch.Analysis.HarmonicGap.mode_contour'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mode_contour

/--
info: 'RiemannResearch.Analysis.HarmonicGap.extend_rational'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extend_rational

/--
info: 'RiemannResearch.Analysis.HarmonicGap.short_iff_sinePalm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms short_iff_sinePalm

/--
info: 'RiemannResearch.Analysis.HarmonicGap.projected_iff_short'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projected_iff_short

/--
info: 'RiemannResearch.Analysis.HarmonicGap.triangle_formula'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms triangle_formula

/--
info: 'RiemannResearch.Analysis.HarmonicGap.scalar_of_band'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalar_of_band

end RiemannResearch.Analysis.HarmonicGap
