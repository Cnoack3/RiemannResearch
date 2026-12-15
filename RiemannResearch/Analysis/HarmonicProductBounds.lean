/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SignedHaarContourTransfer
import RiemannResearch.Analysis.ParetoSignedHarmonics
import RiemannResearch.Analysis.GeometricCoefficientRecovery
import RiemannResearch.Analysis.ScalarSuccessorRecovery
import RiemannResearch.Analysis.HarmonicSuccessorModes
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.ProjectedGapIdentifiability
import RiemannResearch.RH.ParetoReflectedGap
import RiemannResearch.RH.ParetoPalmModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! # A quantitative remainder in the harmonic product criterion

Source: the requested ShortSigned problem at small positive bands.
No distributional assumption on the actual zeros enters the estimates.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap

open ParetoGap ActualOrdinatePath SinePalmGapBlockSieve DyadicFirstGapContour
open RiemannResearch.RH.Pareto.ResidueMellin (mode neg_mode)
open InfiniteDyadicPrimePath (count count_atTop)
open MontgomeryPositiveGap

/-- The negative shift supplies a linear envelope that vanishes with the
band. This estimate requires only one moment of the normalized gap. -/
theorem mode_linear {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 0 < m) :
    4 * (m:ℝ) * mode (-(m:ℤ)) x ≤ x := by
  have hm' : (0:ℝ) < m := by positivity
  have ha := Real.abs_sin_le_abs (x := Real.pi*x)
  have hs := mul_self_le_mul_self (abs_nonneg _) ha
  rw [← sq,← sq,sq_abs,sq_abs,mul_pow] at hs
  rw [neg_mode hx hm,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*(m:ℝ) by positivity),
    mul_nonneg (mul_nonneg hx (sq_nonneg Real.pi)) (sq_nonneg (x-(m:ℝ)))]

theorem mode_small {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : mode (signedShift j) x ≤ x/4 := by
  have h : 4 * ((j+1:ℕ):ℝ) * mode (signedShift j) x ≤ x :=
    mode_linear hx (Nat.succ_pos j)
  have h' := (mode_unit (signedShift j) x).1
  rw [Nat.cast_add,Nat.cast_one] at h
  linarith only [h,mul_nonneg (show 0 ≤ (j:ℝ) by positivity) h']

theorem clipped_mode_le {R b : ℝ} (hr : 0 ≤ R) (hb : 0 < b) (j : ℕ) :
    scalarMode b (clipLaw R) (signedShift j) ≤ b/4 := by
  have hi : Integrable (fun y : ℝ => y) (sineFirstGapLaw : Measure ℝ) := by
    by_contra h
    have hh := sineFirstGapLaw_mean
    rw [integral_undef h] at hh
    exact zero_ne_one hh
  rw [scalarMode,clipLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (show Continuous (fun y : ℝ => min y R) by fun_prop).measurable.aemeasurable
      (show Continuous (fun y : ℝ => mode (signedShift j) (b*y)) by
        unfold mode; fun_prop).aestronglyMeasurable]
  refine le_trans (b := ∫ y : ℝ, b/4 * y ∂sineFirstGapLaw) ?_ ?_
  · refine integral_mono_of_nonneg (ae_of_all _ fun _ => (mode_unit _ _).1)
      (hi.const_mul _) ?_
    have hp : ∀ᵐ y ∂(sineFirstGapLaw : Measure ℝ), 0 ≤ y :=
      ae_iff.mpr (measure_mono_null (fun y hy => (lt_of_not_ge hy).le)
        sineFirstGapLaw_Iic_zero)
    filter_upwards [hp] with y hy
    have hl := mode_small (mul_nonneg hb.le (le_min hy hr)) j
    linarith only [hl,mul_le_mul_of_nonneg_left (min_le_left y R) hb.le]
  · rw [integral_const_mul,sineFirstGapLaw_mean,mul_one]

theorem empirical_mode_le {T b : ℝ} (ht : 1 < T) (hc : 0 < count T)
    (hb : 0 < b) (j : ℕ) :
    scalarMode b (dyadicLaw T) (signedShift j) ≤ b/4 * mean T (fun i => realGap T i 0) := by
  have he := average_exact b (fun _ : Fin 1 => 0) (fun _ => signedShift j) hc
  simp only [averages,Fin.prod_univ_one,scalar_marginal] at he
  rw [← he,← mean_mul]
  apply mean_mono
  intro i _
  have hp := mul_nonneg (positive_scale ht).le (edgeGap_nonneg T i 0)
  exact (mode_small (mul_nonneg hb.le (show 0 ≤ realGap T i 0 from hp)) j).trans_eq (by ring)

theorem signedMode_small {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ j, |signedMode b T j| ≤ b/4 + ε := by
  have hm := (mean_gap 0).const_mul (b/4)
  rw [mul_one] at hm
  filter_upwards [eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0,
    hm.eventually_lt_const (lt_add_of_pos_right _ he)] with T ht hn hT j
  rw [signedMode_eq ht hn,abs_le]
  have hr : 0 ≤ 8 * unfoldingScale T := mul_nonneg (by norm_num) (positive_scale ht).le
  constructor
  · linarith only [clipped_mode_le hr hb j,(scalarMode_mem b (dyadicLaw T) (signedShift j)).1,he]
  · linarith only [(scalarMode_mem b (clipLaw (8*unfoldingScale T)) (signedShift j)).1,
      (empirical_mode_le ht hn hb j).trans hT.le]

/-- Both transfers are uniform over every finite degree and every weight
between zero and one half, even when the weight is selected after T. -/
theorem uniform_signed_transfer {α b ε : ℝ} (ha : 0 < α) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t ∈ Set.Icc (0:ℝ) (1/2), ∀ N : ℝ → ℕ,
      |harmonicTest N b (centered α b) T t - signedTest N b T t| ≤ ε ∧
      |harmonicTest N b (probe α b) T t - signedTest N b T t| ≤ ε := by
  have h₁ := geomTest_uniform (A := harmonicError b (centered α b)) (B := signedMode b)
    (by norm_num : (0:ℝ)<3) (by
      filter_upwards [harmonicError_bound ha hb,signedMode_bound b] with T h h' j
      exact (abs_sub _ _).trans ((add_le_add (h j).1 (h' j)).trans_eq (by norm_num)))
    (signedMode_transfer _ (fun r k => centered_limit ha hb r k)) he
  have h₂ := geomTest_uniform (A := harmonicError b (probe α b)) (B := signedMode b)
    (by norm_num : (0:ℝ)<3) (by
      filter_upwards [harmonicError_bound ha hb,signedMode_bound b] with T h h' j
      exact (abs_sub _ _).trans ((add_le_add (h j).2 (h' j)).trans_eq (by norm_num)))
    (signedMode_transfer _ (fun r k => probe_limit ha hb r k)) he
  filter_upwards [h₁,h₂] with T h h' t ht N
  exact ⟨h t ht (N T),h' t ht (N T)⟩

theorem short_test_estimates {α b ε : ℝ} (ha : 0 < α) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t ∈ Set.Icc (0:ℝ) (1/2), ∀ N : ℝ → ℕ,
      |signedTest N b T t| ≤ b/2 + ε ∧
      |harmonicTest N b (centered α b) T t| ≤ b/2 + ε ∧
      |harmonicTest N b (probe α b) T t| ≤ b/2 + ε := by
  filter_upwards [signedMode_small hb (by positivity : 0 < ε/4),
    uniform_signed_transfer ha hb (half_pos he)] with T h h' t ht N
  have hs : |signedTest N b T t| ≤ 2 * (b/4 + ε/4) :=
    geomTest_bound (by positivity) h ht.1 ht.2 0 (N T)
  obtain ⟨hc,hp⟩ := h' t ht N
  refine ⟨by linarith only [hs,he],?_,?_⟩
  · rw [← sub_add_cancel (harmonicTest N b (centered α b) T t) (signedTest N b T t)]
    exact (abs_add_le _ _).trans ((add_le_add hc hs).trans_eq (by ring))
  · rw [← sub_add_cancel (harmonicTest N b (probe α b) T t) (signedTest N b T t)]
    exact (abs_add_le _ _).trans ((add_le_add hp hs).trans_eq (by ring))

/-- The residual allowance is b²/4. Eliminating it for one fixed b > 0
would settle the signed first-spacing problem. -/
theorem short_product_estimates {n : ℕ} (hn : 0 < n) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T in atTop, ∀ x ∈ Set.Icc (0:ℝ) (1/2), ∀ y ∈ Set.Icc (0:ℝ) (1/2),
      ∀ N : ℝ → ℕ,
      |signedTest N b T x * signedTest N b T y| ≤ b^2/4 + ε ∧
      |harmonicTest N b (centered (RiemannResearch.RH.Pareto.ReflectedTransport.ell n /
        (2*Real.pi)) b) T x * harmonicTest N b (centered
        (RiemannResearch.RH.Pareto.ReflectedTransport.ell n / (2*Real.pi)) b) T y| ≤ b^2/4 + ε ∧
      |harmonicTest N b (projectedProbe n b) T x *
        harmonicTest N b (projectedProbe n b) T y| ≤ b^2/4 + ε := by
  let d := min 1 (ε/(b+1))
  have hd : 0 < d := by unfold d; positivity
  have hs : (b/2 + d)*(b/2 + d) ≤ b^2/4 + ε := by
    have h₁ : d ≤ 1 := min_le_left _ _
    have h₂ : d ≤ ε/(b+1) := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_left h₁ hd.le,(le_div_iff₀ (by positivity)).mp h₂]
  have hmul {a c : ℝ} (ha : |a| ≤ b/2 + d) (hc : |c| ≤ b/2 + d) :
      |a*c| ≤ b^2/4 + ε := by
    rw [abs_mul]
    exact (mul_le_mul ha hc (abs_nonneg _) (by positivity)).trans hs
  filter_upwards [short_test_estimates (site_scale_pos hn) hb hd] with T h x hx y hy N
  rw [projectedProbe_eq]
  obtain ⟨a,c,p⟩ := h x hx N
  obtain ⟨a',c',p'⟩ := h y hy N
  exact ⟨hmul a a',hmul c c',hmul p p'⟩

/--
info: 'RiemannResearch.Analysis.HarmonicGap.mode_linear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mode_linear

/--
info: 'RiemannResearch.Analysis.HarmonicGap.clipped_mode_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clipped_mode_le

/--
info: 'RiemannResearch.Analysis.HarmonicGap.empirical_mode_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms empirical_mode_le

/--
info: 'RiemannResearch.Analysis.HarmonicGap.signedMode_small'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signedMode_small

/--
info: 'RiemannResearch.Analysis.HarmonicGap.uniform_signed_transfer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uniform_signed_transfer

/--
info: 'RiemannResearch.Analysis.HarmonicGap.short_test_estimates'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms short_test_estimates

/--
info: 'RiemannResearch.Analysis.HarmonicGap.short_product_estimates'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms short_product_estimates

end RiemannResearch.Analysis.HarmonicGap
