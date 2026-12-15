import RiemannResearch.Analysis.ParetoGapWasserstein
import RiemannResearch.Analysis.ParetoGapCube
import RiemannResearch.Analysis.ParetoGapSurvival
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.ActualOrdinatePathLaw
import RiemannResearch.Analysis.UniformLabelLimits
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# One-sided gap tests determine the two-sided law

Source: the projection criterion from §3 of Christian Noack's reflected
Landau rows note. The target is a specified probability law on nonnegative
paths with each coordinate of mean one. No stationarity assumption is required.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ParetoGap
open InfiniteDyadicPrimePath (count count_atTop)

def survival {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) :=
  ∫ x, if s < X x then (1 : ℝ) else 0 ∂μ

theorem survival_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hx : Measurable X) (s : ℝ) : ContinuousWithinAt (survival μ X) (Ioi s) s := by
  unfold ContinuousWithinAt survival
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun t =>
      (measurable_const.ite (measurableSet_lt measurable_const hx)
        measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by split <;> norm_num
  · exact integrable_const _
  apply Eventually.of_forall
  intro x
  by_cases h : s < X x
  · rw [if_pos h]
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with v hv
    exact (if_pos (show v < X x from hv)).symm
  rw [if_neg h]
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (if_neg (not_lt.mpr ((not_lt.mp h).trans (le_of_lt hv)))).symm

theorem layer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hx : Measurable X) (hn : ∀ᵐ x ∂μ, 0 ≤ X x) (hi : Integrable X μ)
    (w : ℝ → ℝ) (hw : Continuous w) (hb : ∀ t, 0 ≤ t → 0 ≤ w t ∧ w t ≤ 1) :
    IntegrableOn (fun s => w s * survival μ X s) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), w s * survival μ X s) = ∫ x, (∫ t in (0 : ℝ)..X x, w t) ∂μ := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F : Ω × ℝ → ℝ := fun p => if p.2 < X p.1 then w p.2 else 0
  have hF : Measurable F :=
    (hw.measurable.comp measurable_snd).ite
      (measurableSet_lt measurable_snd (hx.comp measurable_fst)) measurable_const
  have hdom (x : Ω) (t : ℝ) (ht : 0 < t) :
      ‖F (x,t)‖ ≤ (Ioo (0 : ℝ) (X x)).indicator (fun _ => (1 : ℝ)) t := by
    by_cases h : t < X x
    · simpa [F, h, ht, abs_of_nonneg (hb t ht.le).1, Set.indicator] using (hb t ht.le).2
    · simp [F, h, Set.indicator]
  have hbound (x : Ω) : Integrable ((Ioo (0 : ℝ) (X x)).indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (by simp : volume (Ioo (0 : ℝ) (X x)) ≠ ⊤)).integrable_indicator
      measurableSet_Ioo
  have hprod : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    constructor
    · apply Eventually.of_forall
      intro x
      apply (hbound x).restrict.mono'
        (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact hdom x t ht
    apply hi.mono' (hF.aestronglyMeasurable.norm.integral_prod_right')
    filter_upwards [hn] with x h
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    apply le_trans _ (show (∫ t, (Ioo 0 (X x)).indicator (fun _ => (1 : ℝ)) t) ≤ X x by
      change (∫ t, (Ioo 0 (X x)).indicator (1 : ℝ → ℝ) t) ≤ X x
      rw [integral_indicator_one measurableSet_Ioo]; simp [Measure.real, h])
    apply le_trans _ (setIntegral_le_integral (s := Ioi 0) (hbound x) (ae_of_all _ (fun _ => by
      simp only [Set.indicator]; split <;> norm_num)))
    apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (hbound x).restrict
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact hdom x t ht
  have he (t : ℝ) : w t * survival μ X t = ∫ x, F (x,t) ∂μ := by
    rw [survival, ← integral_const_mul]
    simp [F, mul_ite]
  simp_rw [he]
  refine ⟨hprod.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun x t => F (x,t)) hprod]
  apply integral_congr_ae
  filter_upwards [hn] with x h
  rw [intervalIntegral.integral_of_le h]
  have hd : (fun t => F (x,t)) = (Iio (X x)).indicator w := by
    ext t
    simp [F, Set.indicator]
  rw [hd, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  exact setIntegral_congr_set Ioo_ae_eq_Ioc

theorem target_of_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hx : Measurable X) (hn : ∀ᵐ x ∂μ, 0 ≤ X x) (hi : Integrable X μ) :
    TailTarget (survival μ X) (∫ x, X x ∂μ) := by
  have h := layer μ X hx hn hi (fun _ => 1) continuous_const (by simp)
  simp only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact ⟨h.1, by simpa using h.2, fun s _ => ⟨integral_nonneg (fun _ => by split <;> norm_num),
    survival_right μ X hx s⟩⟩

theorem laplace_layer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hx : Measurable X) (hn : ∀ᵐ x ∂μ, 0 ≤ X x) (hi : Integrable X μ) :
    IntegrableOn (fun s => Real.exp (-s) * survival μ X s) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), Real.exp (-s) * survival μ X s) =
      1 - (∫ x, Real.exp (-X x) ∂μ) := by
  have h := layer μ X hx hn hi (fun s => Real.exp (-s)) (by fun_prop)
    (fun s hs => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩)
  have he (a : ℝ) : (∫ t in (0 : ℝ)..a, Real.exp (-t)) = 1 - Real.exp (-a) := by
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-t)) t := by
      simpa using! (((hasDerivAt_id' t).neg.exp).neg)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-t))).intervalIntegrable _ _)]
    simp
    ring
  have hex : Integrable (fun x => Real.exp (-X x)) μ := by
    apply (integrable_const (1 : ℝ)).mono' ((hx.neg.exp).aestronglyMeasurable)
    filter_upwards [hn] with x h
    simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  simp_rw [he] at h
  rw [integral_sub (integrable_const _) hex, integral_const] at h
  simpa using h

open ProbabilityTheory ActualOrdinatePath GapCube

theorem uniform_support {E : Type*} [MeasurableSpace E] {N : ℕ} {P : E → Prop} (hn : 0 < N)
    (f : ℕ → E) (h : ∀ j, P (f j)) (hm : MeasurableSet {x | P x}) :
    ∀ᵐ x ∂(UniformLabels.law N f : Measure E), P x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let g : Fin (m+1) → E := fun j => f j.val
  have hg : Measurable g := Measurable.of_discrete
  have he : (UniformLabels.law (m+1) f : Measure E) =
      Measure.map g (PMF.uniformOfFintype (Fin (m+1))).toMeasure := by
    change ((PMF.uniformOfFintype (Fin (m+1))).map g).toMeasure = _
    exact (PMF.toMeasure_map g _ hg).symm
  rw [he, ae_map_iff hg.aemeasurable hm]
  exact Eventually.of_forall fun i => h i.val

theorem uniform_integrable {N : ℕ} (hn : 0 < N) (f : ℕ → Path)
    (X : Path → ℝ) (hx : Measurable X) : Integrable X (UniformLabels.law N f) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let g : Fin (m+1) → Path := fun j => f j.val
  have hg : Measurable g := Measurable.of_discrete
  have he : (UniformLabels.law (m+1) f : Measure Path) =
      Measure.map g (PMF.uniformOfFintype (Fin (m+1))).toMeasure := by
    change ((PMF.uniformOfFintype (Fin (m+1))).map g).toMeasure = _
    exact (PMF.toMeasure_map g _ hg).symm
  rw [he, integrable_map_measure hx.aestronglyMeasurable hg.aemeasurable]
  exact (continuous_of_discreteTopology : Continuous (X ∘ g)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def actualLaw (T : ℝ) : ProbabilityMeasure Path := UniformLabels.law (count T) (realGap T)

theorem actual_nn {T : ℝ} (ht : 1 < T) (hc : 0 < count T) :
    ∀ᵐ x ∂(actualLaw T : Measure Path), nonneg x := by
  apply uniform_support hc (realGap T)
  · exact fun j i => mul_nonneg (positive_scale ht).le (edgeGap_nonneg _ _ _)
  · simp only [nonneg, ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

theorem empirical_tail {T : ℝ} (hc : 0 < count T) (f : ℕ → Path) (X : Path → ℝ)
    (hx : Measurable X) :
    survival (UniformLabels.law (count T) f) X = tail T (fun j => X (f j)) := by
  funext s
  exact UniformLabels.integral_law _ hc f (fun x => if s < X x then (1 : ℝ) else 0)
    (measurable_const.ite (measurableSet_lt measurable_const hx) measurable_const)

theorem projection_cont {d : ℕ} (r : Fin d → ℤ) (a : Fin d → ℝ) :
    Continuous (projection r a) := by
  unfold projection
  fun_prop

theorem projection_nn {d : ℕ} (r : Fin d → ℤ) {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    {x : Path} (hx : nonneg x) : 0 ≤ projection r a x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hx _)

structure UnitGaps (Q : ProbabilityMeasure Path) : Prop where
  support : ∀ᵐ x ∂(Q : Measure Path), nonneg x
  integrable : ∀ i, Integrable (fun x : Path => x i) (Q : Measure Path)
  mean_one : ∀ i : ℤ, (∫ x : Path, x i ∂Q) = 1

theorem UnitGaps.proj_int {Q : ProbabilityMeasure Path} (hq : UnitGaps Q)
    {d : ℕ} (r : Fin d → ℤ) (a : Fin d → ℝ) :
    Integrable (projection r a) (Q : Measure Path) :=
  integrable_finsetSum _ fun i _ => (hq.integrable (r i)).const_mul (a i)

theorem UnitGaps.target {Q : ProbabilityMeasure Path} (hq : UnitGaps Q)
    {d : ℕ} (r : Fin d → ℤ) {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    TailTarget (survival Q (projection r a)) (∑ i, a i) := by
  have he : (∫ x, projection r a x ∂Q) = ∑ i, a i := by
    unfold projection
    rw [integral_finsetSum _ fun i _ => (hq.integrable (r i)).const_mul (a i)]
    simp only [integral_const_mul, hq.mean_one, mul_one]
  rw [← he]
  exact target_of_law _ _ (projection_cont r a).measurable
    (hq.support.mono fun x hx => projection_nn r ha hx) (hq.proj_int r a)

theorem UnitGaps.of_mean {Q : ProbabilityMeasure Path}
    (hs : ∀ᵐ x ∂(Q : Measure Path), nonneg x)
    (hm : ∀ i : ℤ, (∫ x : Path, x i ∂Q) = 1) : UnitGaps Q := by
  refine ⟨hs, fun i => ?_, hm⟩
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans (hm i))

theorem laplace_dist {μ ν : Measure Path} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Path → ℝ) (hx : Measurable X) (hp : ∀ᵐ x ∂μ, 0 ≤ X x) (hq : ∀ᵐ x ∂ν, 0 ≤ X x)
    (hpi : Integrable X μ) (hqi : Integrable X ν) :
    dist (∫ x, Real.exp (-X x) ∂μ) (∫ x, Real.exp (-X x) ∂ν) ≤
      ∫ s in Ioi (0 : ℝ), |survival μ X s - survival ν X s| := by
  obtain ⟨hi,he⟩ := laplace_layer μ X hx hp hpi
  obtain ⟨hi',he'⟩ := laplace_layer ν X hx hq hqi
  rw [Real.dist_eq, ← abs_neg, show -((∫ x, Real.exp (-X x) ∂μ) -
      (∫ x, Real.exp (-X x) ∂ν)) = (1 - ∫ x, Real.exp (-X x) ∂μ) -
        (1 - ∫ x, Real.exp (-X x) ∂ν) by ring, ← he, ← he', ← integral_sub hi hi',
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (((target_of_law μ X hx hp hpi).1.sub
    (target_of_law ν X hx hq hqi).1).abs)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (le_of_lt hs)))

theorem lap_projection (s : List ℤ) (x : Path) :
    lap s x = Real.exp (-projection s.get (fun _ => 1) x) := by
  have he : s.map x = List.ofFn (fun i => x (s.get i)) := by
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  simp only [lap, he, List.sum_ofFn, projection, one_mul]

/-- Repeated offsets encode all nonnegative integer weights. -/
def JointTests (E : Sites) (Q : ProbabilityMeasure Path) : Prop :=
  ∀ (d : ℕ) (r : Fin d → ℤ),
    Lower (fun T => tail T (fun j => projection r (fun _ => 1) (rowGap E T j)))
      (survival Q (projection r (fun _ => 1)))

theorem laplace_converges {E : Sites} (hE : HasTwo E) {Q : ProbabilityMeasure Path}
    (hq : UnitGaps Q) (hl : JointTests E Q) (s : List ℤ) :
    Tendsto (fun T => ∫ x, lap s x ∂actualLaw T) atTop (𝓝 (∫ x, lap s x ∂Q)) := by
  let a : Fin s.length → ℝ := fun _ => 1
  have ha : ∀ i, 0 ≤ a i := fun i => zero_le_one
  have h0 := integrated_projection_of_lower hE s.get ha (hq.target s.get ha) (hl _ s.get)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ h0
  filter_upwards [eventually_gt_atTop (1 : ℝ), count_atTop.eventually_gt_atTop 0] with T ht hc
  have hx := (projection_cont s.get a).measurable
  have h := laplace_dist (μ := (actualLaw T : Measure Path)) (ν := (Q : Measure Path))
    (projection s.get a) hx
    ((actual_nn ht hc).mono fun _ h => projection_nn s.get ha h)
    (hq.support.mono fun _ h => projection_nn s.get ha h)
    (uniform_integrable hc _ _ hx) (hq.proj_int s.get a)
  simp only [actualLaw, empirical_tail hc _ _ hx] at h
  simp only [lap_projection]
  exact h

theorem law_of_tests {E : Sites} (hE : HasTwo E) {Q : ProbabilityMeasure Path}
    (hq : UnitGaps Q) (hl : JointTests E Q) : Tendsto actualLaw atTop (𝓝 Q) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro t ht
  apply tendsto_of_laplace _ hq.support (fun s => (laplace_converges hE hq hl s).comp ht)
  filter_upwards [ht.eventually_gt_atTop 1, (count_atTop.comp ht).eventually_gt_atTop 0]
    with n hn hc
  exact actual_nn hn hc

theorem survival_measure (μ : Measure Path) (X : Path → ℝ) (hx : Measurable X) (s : ℝ) :
    survival μ X s = μ.real {x | s < X x} := by
  rw [← integral_indicator_one (measurableSet_lt measurable_const hx)]
  simp [Set.indicator, survival]

theorem lower_of_law {f : ℝ → ℕ → Path} {Q : ProbabilityMeasure Path}
    (h : Tendsto (fun T => UniformLabels.law (count T) (f T)) atTop (𝓝 Q))
    (X : Path → ℝ) (hx : Continuous X) :
    Lower (fun T => tail T (fun j => X (f T j))) (survival Q X) := by
  intro s _ b hb
  by_cases hb' : b ≤ 0
  · exact Eventually.of_forall fun T => hb'.trans (tail_nn T _ _)
  rw [survival_measure _ _ hx.measurable] at hb
  have hb0 := (not_le.mp hb').le
  have hlt := (ENNReal.ofReal_lt_iff_lt_toReal hb0 (measure_ne_top _ _)).mpr hb
  have hv := hlt.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (isOpen_lt (continuous_const (y := (s : ℝ))) hx))
  filter_upwards [eventually_lt_of_lt_liminf hv, count_atTop.eventually_gt_atTop 0] with T ht hc
  rw [← empirical_tail hc _ _ hx.measurable, survival_measure _ _ hx.measurable]
  exact le_of_lt ((ENNReal.ofReal_lt_iff_lt_toReal hb0 (measure_ne_top _ _)).mp ht)

theorem tests_iff_law {E : Sites} (hE : HasTwo E) {Q : ProbabilityMeasure Path}
    (hq : UnitGaps Q) : JointTests E Q ↔ Tendsto actualLaw atTop (𝓝 Q) := by
  refine ⟨law_of_tests hE hq, ?_⟩
  intro h d r
  have ha : ∀ _ : Fin d, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  exact (projected_lower_iff hE r ha (hq.target r ha).right).mpr
    (lower_of_law (f := realGap) h _ (projection_cont r _))

theorem tests_iff_row_law {E : Sites} (hE : HasTwo E) {Q : ProbabilityMeasure Path}
    (hq : UnitGaps Q) :
    JointTests E Q ↔ Tendsto (fun T => UniformLabels.law (count T) (rowGap E T)) atTop (𝓝 Q) := by
  refine ⟨fun h => ?_, fun h _ r => lower_of_law h _ (projection_cont r _)⟩
  apply tendsto_iff_seq_tendsto.mpr
  intro t ht
  exact (path_laws_iff hE t ht Q).mpr ((law_of_tests hE hq h).comp ht)

/-- Once these countably many tests hold, all real nonnegative projections
have convergent integrated survival functions. -/
theorem JointTests.all_projections {E : Sites} (hE : HasTwo E) {Q : ProbabilityMeasure Path}
    (hq : UnitGaps Q) (hl : JointTests E Q) {d : ℕ} (r : Fin d → ℤ)
    {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Tendsto (fun T => ∫ s in Ioi (0 : ℝ),
      |tail T (fun j => projection r a (realGap T j)) s - survival Q (projection r a) s|)
      atTop (𝓝 0) :=
  integrated_projection_of_lower hE r ha (hq.target r ha)
    (lower_of_law ((tests_iff_row_law hE hq).mp hl) _ (projection_cont r a))

open PrimeCountingWindow

/-- To specialize the integral test to the first gap, only the marginal
identification is needed, independently of all joint projections. -/
theorem first_integrated {E : Sites} (hE : HasTwo E) {Q : ProbabilityMeasure Path}
    (hq : UnitGaps Q) (hf : survival Q (fun x : Path => x 0) = palmTwoGapVoid 0)
    (hl : Lower (angularTail E) (palmTwoGapVoid 0)) :
    Tendsto (fun T => ∫ s in Ioi (0 : ℝ),
      |tail T (fun j => realGap T j 0) s - palmTwoGapVoid 0 s|) atTop (𝓝 0) := by
  have h := target_of_law (Q : Measure Path) (fun x => x 0) (measurable_pi_apply 0)
    (hq.support.mono fun _ hx => hx 0) (hq.integrable 0)
  rw [hf, hq.mean_one] at h
  apply integrated_tail h _ (mean_gap 0) ((angular_palm_iff hE).mp hl)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht j
  exact mul_nonneg (positive_scale ht).le (edgeGap_nonneg _ _ _)

end RiemannResearch.Analysis.ParetoGap
