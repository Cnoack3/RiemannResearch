/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoSignedHarmonics
import RiemannResearch.Analysis.GeometricCoefficientRecovery
import RiemannResearch.Analysis.ShortBandFredholmContour
import RiemannResearch.Analysis.SineMarginalContour
import RiemannResearch.Analysis.SinePalmMarginal
import RiemannResearch.Analysis.SineFredholmSurvival
import RiemannResearch.Analysis.ScalarSuccessorRecovery
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.HarmonicFejerBackground
import RiemannResearch.Analysis.HarmonicSuccessorModes
import RiemannResearch.Analysis.ProjectedGapIdentifiability
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.FixedBandGapModes
import RiemannResearch.Analysis.OrdinateLagPhase
import RiemannResearch.Analysis.HarmonicSubcriticalBands
import RiemannResearch.RH.ParetoReflectedGap
import RiemannResearch.RH.ParetoPalmModes
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer between signed contour integrals and Haar–FMZ tests

Source: the requested ShortSigned comparison. The contour starts at zero
and ends at the full dyadic cutoff. The clipped sine reference retains
its boundary contribution. The geometric order may grow arbitrarily.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open Set SinePalmGapBlockSieve SinePalmFirstGapContour DyadicFirstGapContour
open ParetoGap OrdinateLagPhase MontgomeryPositiveGap
open RiemannResearch.RH.Pareto.ResidueMellin (mode)
open InfiniteDyadicPrimePath (count count_atTop)

def clipLaw (R : ℝ) : ProbabilityMeasure ℝ :=
  sineFirstGapLaw.map (show Continuous (fun y : ℝ => min y R) by fun_prop).measurable.aemeasurable

theorem clip_char {R : ℝ} (hr : 0 ≤ R) (q : ℝ) :
    charFun (clipLaw R : Measure ℝ) q = fredholmIntegral q R := by
  have he : charFun (clipLaw R : Measure ℝ) q = ∫ y, phase q y ∂clipLaw R := by
    rw [charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with y
    simp only [phase,Complex.ofReal_mul,mul_comm Complex.I]
  rw [he,canonical_clipped q hr,clipLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (show Continuous (fun y : ℝ => min y R) by fun_prop).measurable.aemeasurable
      (show Continuous (phase q) by unfold phase; fun_prop).aestronglyMeasurable]

theorem clip_limit (b : ℝ) (k : ℤ) :
    Tendsto (fun T => scalarMode b (clipLaw (8 * unfoldingScale T)) k) atTop
      (𝓝 (scalarMode b sineFirstGapLaw k)) := by
  have hl := scale_limit.const_mul_atTop (by norm_num : (0:ℝ) < 8)
  have hh (R : ℝ) : scalarMode b (clipLaw R) k =
      ∫ y, mode k (b * min y R) ∂sineFirstGapLaw := by
    rw [scalarMode,clipLaw,ProbabilityMeasure.toMeasure_map,
      integral_map (show Continuous (fun y : ℝ => min y R) by fun_prop).measurable.aemeasurable
        (show Continuous (fun y : ℝ => mode k (b*y)) by unfold mode; fun_prop).aestronglyMeasurable]
  simp_rw [hh]
  unfold scalarMode
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun T => (show Continuous
      (fun y : ℝ => mode k (b * min y (8 * unfoldingScale T))) by
        unfold mode; fun_prop).aestronglyMeasurable
  · apply Eventually.of_forall
    intro T
    apply ae_of_all
    intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (mode_unit _ _).1]
    exact (mode_unit _ _).2
  · exact integrable_const _
  · apply ae_of_all
    intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [hl.eventually_ge_atTop y] with T ht
    rw [min_eq_left ht]

/-- One triangular projection of the actual signed difference. -/
def signedMode (b T : ℝ) (j : ℕ) :=
  ∫ u in Ioc (0:ℝ) 1, triangleValue b (signedShift j)
    (fun q => signedFredholmDifference T q (8 * unfoldingScale T)) u

theorem signedMode_eq {T : ℝ} (ht : 1 < T) (hn : 0 < count T) (b : ℝ) (j : ℕ) :
    signedMode b T j = scalarMode b (dyadicLaw T) (signedShift j) -
      scalarMode b (clipLaw (8 * unfoldingScale T)) (signedShift j) := by
  have hr : 0 ≤ 8 * unfoldingScale T := mul_nonneg (by norm_num) (positive_scale ht).le
  have h₁ := triangle_formula b (signedShift j) (dyadicLaw T)
  have h₂ := triangle_formula b (signedShift j) (clipLaw (8 * unfoldingScale T))
  rw [signedMode,← h₁.2,← h₂.2,← integral_sub h₁.1 h₂.1]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  simp only [triangleValue,signedFredholmDifference_eq,dyadicLaw_charFun
    (zero_lt_one.trans ht).le hn,spectrum_eq_full_contour ht hn,clip_char hr,mul_sub,Complex.sub_re]

theorem signedMode_bound (b : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ j, |signedMode b T j| ≤ 1 := by
  filter_upwards [eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0] with T ht hn j
  rw [signedMode_eq ht hn,abs_le]
  obtain ⟨hl,hu⟩ := scalarMode_mem b (dyadicLaw T) (signedShift j)
  obtain ⟨hl',hu'⟩ := scalarMode_mem b (clipLaw (8 * unfoldingScale T)) (signedShift j)
  exact ⟨by linarith only [hl,hu'],by linarith only [hu,hl']⟩

theorem signedMode_transfer {b : ℝ} (f : ℝ → ℤ → ℕ → ℤ → ℝ)
    (hf : ∀ {d : ℕ} (r k : Fin d → ℤ),
      Tendsto (fun T => averages r k f T - frequencies b r (actualLaw T) k) atTop (𝓝 0))
    (j : ℕ) :
    Tendsto (fun T => harmonicError b f T j - signedMode b T j) atTop (𝓝 0) := by
  let k := signedShift j
  have hh := hf (fun _ : Fin 1 => 0) (fun _ => k)
  simp only [scalar_marginal,averages,Fin.prod_univ_one] at hh
  have hm := hh.add ((clip_limit b k).sub_const (scalarMode b sineFirstGapLaw k))
  rw [sub_self,zero_add] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),count_atTop.eventually_gt_atTop 0] with T ht hn
  rw [harmonicError,signedMode_eq ht hn,firstTest]
  unfold k
  ring

def signedTest (N : ℝ → ℕ) (b T t : ℝ) :=
  geomTest (signedMode b T) t 0 (N T)

theorem centered_signed_limit {α b : ℝ} (ha : 0 < α) (hb : 0 < b)
    {N : ℝ → ℕ} (hn : Tendsto N atTop atTop) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    Tendsto (fun T => harmonicTest N b (centered α b) T t - signedTest N b T t)
      atTop (𝓝 0) := by
  apply geomTest_comparison (A := harmonicError b (centered α b)) (B := signedMode b)
    (by norm_num : (0:ℝ)<3) _ (signedMode_transfer _ (fun r k => centered_limit ha hb r k)) hn ht hu
  filter_upwards [harmonicError_bound ha hb,signedMode_bound b] with T h h' j
  exact (abs_sub _ _).trans (((add_le_add (h j).1 (h' j))).trans_eq (by norm_num))

/-- The full signed difference is tested through a single one-sided
product comparison. Frequencies in the integral lie in [0,2πb]. -/
theorem signed_product_iff {N : ℝ → ℕ} (hn : Tendsto N atTop atTop)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ProductUpper (signedTest N b) ↔ ShortSigned B := by
  unfold signedTest
  rw [geomTest_iff (by norm_num : (0:ℝ)<1) (signedMode_bound b) hn,
    ← centered_product_iff hn one_pos hb hB,harmonicTest_iff hn _ _
      ((harmonicError_bound one_pos hb).mono fun _ h j => (h j).1)]
  have he (j : ℕ) :=
    signedMode_transfer (b := b) (centered 1 b)
      (fun r k => centered_limit one_pos hb r k) j
  constructor
  · intro h m hm
    cases m with
    | zero => omega
    | succ j =>
      have hh := ((he j).add (h j)).add_const (scalarMode b sineFirstGapLaw (signedShift j))
      simpa only [harmonicError,sub_add_cancel,zero_add,signedShift] using hh
  · intro h j
    have hh : Tendsto (fun T => harmonicError b (centered 1 b) T j) atTop (𝓝 0) := by
      simpa only [harmonicError,signedShift,sub_self] using (h (j+1) (by omega)).sub_const
        (scalarMode b sineFirstGapLaw (signedShift j))
    simpa only [sub_sub_cancel,sub_zero] using hh.sub (he j)

/-- The sharp Haar–FMZ correction, including its first term. It holds
before any convergence assumption on the joint or first-gap laws. -/
theorem ae_weighted_background :
    ∀ᵐ α : ℝ ∂volume, 0 < α → ∀ b : ℝ, 0 < b → b < 2 →
      ∀ (N : ℝ → ℕ), Tendsto N atTop atTop → ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      Tendsto (fun T => (bins α b T : ℝ) *
        (harmonicTest N b (probe α b) T t - harmonicTest N b (centered α b) T t))
        atTop (𝓝 (1 / (1-t))) := by
  filter_upwards [ae_relative_successor,HorizontalCircle.ae_all_subcritical]
    with α h hsub ha b hb hlt N hn t ht hu
  let A := harmonicError b (probe α b)
  let B := harmonicError b (centered α b)
  let E (T : ℝ) (j : ℕ) := (bins α b T : ℝ) * (A T j - B T j) - 1
  have hz (j : ℕ) : Tendsto (fun T => E T j) atTop (𝓝 0) := by
    simpa only [E,A,B,harmonicError,firstTest,sub_sub_sub_cancel_right,sub_self]
      using (h ha b hb hlt (fun _ => signedShift j) (fun _ => 0)).sub_const 1
  have hbound : ∀ᶠ T in atTop, ∀ j, |E T j| ≤ 1 := by
    filter_upwards [independent_relative ha hb (hsub ha b hb.le hlt) 1 one_pos,
      (bins_grow ha hb).eventually_gt_atTop 0,count_atTop.eventually_gt_atTop 0]
      with T hT hm hc j
    let F (i : ℕ) := independent α T (bins α b T) (shift α b T (signedShift j) i 0)
    have ha' : A T j - B T j = mean T F := by
      unfold A B harmonicError firstTest
      rw [sub_sub_sub_cancel_right]
      unfold centered ParetoGap.mean F
      rw [Finset.sum_sub_distrib,sub_div,sub_sub_cancel]
    unfold E
    rw [ha',← mean_mul,abs_le]
    have hf (i : ℕ) : |(bins α b T:ℝ) * F i - 1| ≤ 1 :=
      hT _ hm le_rfl (shift α b T (signedShift j) i 0)
    constructor
    · have hx : 0 ≤ mean T (fun i => (bins α b T:ℝ) * F i) :=
        mean_nonneg fun i _ => by linarith only [(abs_le.mp (hf i)).1]
      linarith only [hx]
    · have hx : mean T (fun i => (bins α b T:ℝ) * F i) ≤ mean T (fun _ => 2) :=
        mean_mono fun i _ => by linarith only [(abs_le.mp (hf i)).2]
      rw [mean_const hc] at hx
      linarith only [hx]
  have hh := geomTest_tendsto one_pos hbound hz hn ht hu
  have hsum : Tendsto (fun T => ∑ i ∈ Finset.range (N T), t^i) atTop
      (𝓝 (1 / (1-t))) := by
    have h1 := hu.trans_lt (by norm_num : (1:ℝ)/2 < 1)
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one ht h1).comp hn
    have hm := (hpow.sub_const 1).div_const (t-1)
    rw [zero_sub,show (-1:ℝ)/(t-1) = 1/(1-t) by rw [← neg_div_neg_eq,neg_neg,neg_sub]] at hm
    simpa only [Function.comp_apply,geom_sum_eq h1.ne] using hm
  have hx := hh.add hsum
  rw [zero_add] at hx
  apply hx.congr
  intro T
  change geomTest (E T) t 0 (N T) + _ =
    (bins α b T : ℝ) * (geomTest (A T) t 0 (N T) - geomTest (B T) t 0 (N T))
  rw [geomTest_sum,geomTest_sum,geomTest_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold E
  ring

/--
info: 'RiemannResearch.Analysis.HarmonicGap.signed_product_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_product_iff

/--
info: 'RiemannResearch.Analysis.HarmonicGap.ae_weighted_background'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ae_weighted_background

/--
info: 'RiemannResearch.Analysis.HarmonicGap.signedMode_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signedMode_eq

/--
info: 'RiemannResearch.Analysis.HarmonicGap.signedMode_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signedMode_bound

/--
info: 'RiemannResearch.Analysis.HarmonicGap.signedMode_transfer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signedMode_transfer

/--
info: 'RiemannResearch.Analysis.HarmonicGap.centered_signed_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centered_signed_limit

end RiemannResearch.Analysis.HarmonicGap
