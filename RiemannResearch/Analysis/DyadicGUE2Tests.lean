import RiemannResearch.Analysis.DyadicVariancePCC
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicAnchoredPairTransfer
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import RiemannResearch.Analysis.DyadicMicroscopicVariance
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Continuous tests for actual dyadic second factorial measures

We work with the occurrence convention of DyadicAnchoredSinePairs, motivated
by Arias de Reyna and Rodgers, https://arxiv.org/abs/2311.13441, Theorem 2(i).
The box at zero is part of the approximation. Consequently equal ordinates
of different labels cannot disappear in the change of test functions.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicAnchoredSinePairs
open MontgomeryPositiveGap DyadicGapVarianceDuality DyadicPrimeGapZeroMode

private def readProfile (T : ℝ) (g : ℝ → ℝ) :=
  anchoredTest T (fun d => g |d|)

private theorem read_mono (T : ℝ) {f g : ℝ → ℝ} (h : ∀ x : ℝ, 0 ≤ x → f x ≤ g x) :
    readProfile T f ≤ readProfile T g := by
  unfold readProfile
  rw [anchoredTest_eq_uniform_labels, anchoredTest_eq_uniform_labels]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _ (abs_nonneg _)

private theorem read_add (T : ℝ) (g f : ℝ → ℝ) :
    readProfile T (fun x => g x + f x) = readProfile T g + readProfile T f := by
  simp only [readProfile, anchoredTest_eq_uniform_labels, Finset.sum_add_distrib, add_div]

private theorem read_sub (T : ℝ) (g f : ℝ → ℝ) :
    readProfile T (fun x => g x - f x) = readProfile T g - readProfile T f := by
  simp only [readProfile, anchoredTest_eq_uniform_labels, Finset.sum_sub_distrib, sub_div]

private theorem read_box (T c b : ℝ) :
    readProfile T (fun x => c * box b x) = c * boxMean T b := by
  simp only [readProfile, boxMean, anchoredTest_eq_uniform_labels, box, abs_abs,
    ← Finset.mul_sum, mul_div_assoc]

private def model (f : ℝ → ℝ) (r : ℝ) :=
  2 * ∫ u in (0:ℝ)..r, f u * sineDensity u

private theorem model_step {a b η : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ u ∈ Icc a b, |f u - f b| ≤ η) :
    |model f b - model f a - f b * (2*sineGapMass b - 2*sineGapMass a)| ≤
      η * (2*sineGapMass b - 2*sineGapMass a) := by
  have hc : Continuous sineDensity := by unfold sineDensity; fun_prop
  have hi : Continuous (fun x => f x * sineDensity x) := by fun_prop
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hi.intervalIntegrable 0 a) (hi.intervalIntegrable a b)
  have hd := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
  change sineGapMass a + _ = sineGapMass b at hd
  have hn (u : ℝ) : 0 ≤ sineDensity u := by
    have hq := (sq_le_sq₀ (abs_nonneg (Real.sinc (Real.pi*u))) zero_le_one).mpr
      (Real.abs_sinc_le_one (Real.pi*u))
    simpa [sineDensity,sub_nonneg,sq_abs] using hq
  have hlo := intervalIntegral.integral_mono_on (μ:=volume) hab
    ((hc.const_mul (f b - η)).intervalIntegrable a b) (hi.intervalIntegrable a b)
    (fun u hu => mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (h u hu)).1]) (hn u))
  have hhi := intervalIntegral.integral_mono_on (μ:=volume) hab
    (hi.intervalIntegrable a b) ((hc.const_mul (f b + η)).intervalIntegrable a b)
    (fun u hu => mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (h u hu)).2]) (hn u))
  rw [intervalIntegral.integral_const_mul] at hlo hhi
  unfold model
  rw [← hs, ← hd]
  apply abs_le.mpr
  constructor <;> linarith only [hlo,hhi]

private theorem approx_profile
    (H : ∀ q : ℝ, 0 ≤ q → Tendsto (fun T => boxMean T q) atTop (𝓝 (2*sineGapMass q)))
    {f : ℝ → ℝ} (hf : Continuous f) {b η : ℝ} (hb : 0 < b) (he : 0 < η) :
    ∃ (g : ℝ → ℝ) (y : ℝ), (∀ u ∈ Icc 0 b, |f u - g u| ≤ η) ∧
      (∀ u : ℝ, b < u → g u = 0) ∧ |model f b - y| ≤ η * (2*sineGapMass b) ∧
      Tendsto (fun T => readProfile T g) atTop (𝓝 y) := by
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=(0:ℝ)) (b:=b)).uniformContinuousOn_of_continuous hf.continuousOn) η he
  have aux (n : ℕ) : ∀ x : ℝ, 0 ≤ x → x ≤ b → x ≤ n * (δ/2) →
      ∃ (g : ℝ → ℝ) (y : ℝ), (∀ u ∈ Icc 0 x, |f u - g u| ≤ η) ∧
        (∀ u : ℝ, x < u → g u = 0) ∧ |model f x - y| ≤ η * (2*sineGapMass x) ∧
        Tendsto (fun T => readProfile T g) atTop (𝓝 y) := by
    induction n with
    | zero =>
      intro x hx _ hn
      have : x = 0 := by exact le_antisymm (by simpa using hn) hx
      subst x
      refine ⟨fun u => f 0 * box 0 u, 0, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have : u = 0 := le_antisymm hu.2 hu.1
        simpa [this,box] using he.le
      · intro u hu
        simp [box,abs_of_pos hu,hu.not_ge]
      · simp [model,sineGapMass]
      · simp_rw [read_box]
        simpa [sineGapMass] using (H 0 le_rfl).const_mul (f 0)
    | succ n ih =>
      intro x hx hxb hn
      let a := max 0 (x-δ/2)
      have ha : 0 ≤ a := le_max_left _ _
      have hax : a ≤ x := max_le hx (by linarith)
      have han : a ≤ n * (δ/2) := by
        push_cast at hn
        exact max_le (by positivity) (by linarith)
      obtain ⟨g,y,hg,hz,hm,ht⟩ := ih a ha (hax.trans hxb) han
      have near (u : ℝ) (hu : u ∈ Icc a x) : |f u - f x| ≤ η := by
        have hd : dist u x < δ := by
          rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)]
          linarith [hu.1,show x-δ/2 ≤ a from le_max_right _ _]
        simpa only [Real.dist_eq] using
          (hcont u ⟨ha.trans hu.1,hu.2.trans hxb⟩ x ⟨hx,hxb⟩ hd).le
      refine ⟨fun u => g u + (f x * box x u - f x * box a u),
        y + (f x * (2*sineGapMass x) - f x * (2*sineGapMass a)), ?_, ?_, ?_, ?_⟩
      · intro u hu
        by_cases hau : u ≤ a
        · simpa only [box,abs_of_nonneg hu.1,if_pos hu.2,if_pos hau,sub_self,add_zero]
            using hg u ⟨hu.1,hau⟩
        · simpa [box,abs_of_nonneg hu.1,hu.2,hau,hz u (not_le.mp hau)] using
            near u ⟨le_of_not_ge hau,hu.2⟩
      · intro u hu
        simp [box,abs_of_pos (hx.trans_lt hu),hu.not_ge,(hax.trans_lt hu).not_ge,
          hz u (hax.trans_lt hu)]
      · have e := model_step hax hf near
        rw [abs_le] at hm e ⊢
        constructor <;> linarith only [hm.1,hm.2,e.1,e.2]
      · simp_rw [read_add, read_sub, read_box]
        exact ht.add (((H x hx).const_mul (f x)).sub ((H a ha).const_mul (f x)))
  obtain ⟨n,hn⟩ := exists_nat_gt (b/(δ/2))
  exact aux n b hb.le le_rfl ((div_lt_iff₀ (by positivity : 0 < δ/2)).mp hn).le

/-- Closed boxes, including the origin, determine the entire compact
continuous test law. No uniform error rate for the boxes is required. -/
theorem dyadicGUE2_iff_boxes :
    DyadicGUE2 ↔ ∀ q : ℝ, 0 ≤ q →
      Tendsto (fun T => boxMean T q) atTop (𝓝 (2*sineGapMass q)) := by
  refine ⟨fun h _ hq => boxMean_tendsto h hq, ?_⟩
  intro H f b hf hb hz
  change Tendsto (fun T => readProfile T f) atTop (𝓝 (model f b))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := 2*sineGapMass b
  have hM : 0 ≤ M := by
    have h := sineGapMass_mono hb.le
    rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at h
    exact mul_nonneg (by norm_num) h
  let η := ε / (2 * (M+1))
  have hη : 0 < η := by unfold η; positivity
  have hh : η * (2*(M+1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨g,y,hg,hg0,hm,ht⟩ := approx_profile H hf hb hη
  have app (u : ℝ) (hu : 0 ≤ u) : |f u - g u| ≤ η * box b u := by
    rcases le_or_gt u b with h|h
    · simpa [box,abs_of_nonneg hu,h] using hg u ⟨hu,h⟩
    · simp [hz u h.le,hg0 u h,box,abs_of_nonneg hu,h.not_ge]
  have hlo : y - η * M > model f b - ε := by
    change |model f b - y| ≤ η * M at hm
    linarith only [hh,hη,(abs_le.mp hm).2]
  have hhi : y + η * M < model f b + ε := by
    change |model f b - y| ≤ η * M at hm
    linarith only [hh,hη,(abs_le.mp hm).1]
  have hw := (H b hb.le).const_mul η
  filter_upwards [(ht.sub hw).eventually_const_lt hlo, (ht.add hw).eventually_lt_const hhi]
    with T hl hr
  have L := read_mono T (f:=fun u => g u - η * box b u) (g:=f)
    (fun u hu => by linarith only [(abs_le.mp (app u hu)).1])
  have U := read_mono T (f:=f) (g:=fun u => g u + η * box b u)
    (fun u hu => by linarith only [(abs_le.mp (app u hu)).2])
  rw [read_sub,read_box] at L
  rw [read_add,read_box] at U
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hl,hr,L,U]

/-- The exact distinction between positive-gap PCC and the occurrence law
is a single scalar limit at zero. -/
theorem dyadicGUE2_iff_pcc_and_ties :
    DyadicGUE2 ↔ PositiveGapPCC ∧ Tendsto tieMean atTop (𝓝 0) := by
  refine ⟨fun h => ⟨positiveGapPCC_of_dyadicGUE2 h, tieMean_tendsto_zero h⟩, ?_⟩
  rintro ⟨hp,ht⟩
  apply dyadicGUE2_iff_boxes.mpr
  intro q hq
  rcases hq.eq_or_lt with h|h
  · subst q
    simpa [sineGapMass] using ht
  · simp_rw [boxMean_eq_ties_add_twice_forward _ hq]
    simpa only [zero_add] using ht.add ((dyadic_forward_limit_of_positiveGapPCC hp h).const_mul 2)

private theorem rescaled_box_limits (h : DyadicGUE2) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T => actualIntervalMean T (-q) q) atTop (𝓝 (2*sineGapMass q)) := by
  let r := fun T => q / (scale T / unfoldingScale T)
  have hr : Tendsto r atTop (𝓝 q) := by
    have hx := (tendsto_const_nhds (x:=q)).div scale_ratio_one one_ne_zero
    rw [div_one] at hx
    exact hx
  have hc : Continuous sineGapMass := intervalIntegral.continuous_primitive
    (fun a b => (show Continuous (fun u : ℝ => 1 - Real.sinc (Real.pi * u) ^ 2) by
      fun_prop).intervalIntegrable a b) 0
  have hstep : ∀ᶠ T : ℝ in atTop,
      0 ≤ r T ∧ boxMean T (r T) = actualIntervalMean T (-q) q := by
    filter_upwards [eventually_gt_atTop (2*Real.pi),
      scale_ratio_one.eventually_const_lt zero_lt_one] with T ht hs
    have h0 : 0 ≤ r T := div_nonneg hq hs.le
    refine ⟨h0, ?_⟩
    rw [boxMean_eq_rescaled ht h0, show r T * (scale T / unfoldingScale T) = q
      from div_mul_cancel₀ q hs.ne']
  have hdiff : Tendsto (fun T => actualIntervalMean T (-q) q - 2*sineGapMass (r T))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hstep,hr.eventually_lt_const (show q < q+1 by linarith),
        uniform_boxes_of_box_limits (dyadicGUE2_iff_boxes.mp h) (q+1) (half_pos he)]
        with T hs hq' hb
    rw [Real.dist_eq,sub_zero,← hs.2]
    exact (hb (r T) ⟨hs.1,hq'.le⟩).trans_lt (half_lt_self he)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add ((hc.tendsto q |>.comp hr).const_mul 2)

/-- Closing the rational variance law is exactly equivalent to closing the
continuous second factorial law, including the change of unfolding. -/
theorem dyadicGUE2_iff_rationalVarianceLaw :
    DyadicGUE2 ↔ RationalVarianceLaw := by
  constructor
  · intro h q hq
    have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
    apply (fixedWidth_variance_iff hq').mpr
    let R := (q : ℝ)
    let F := fun (T v : ℝ) => actualIntervalMean T (-(R-v)) (R-v)
    let G := fun v : ℝ => 2*sineGapMass (R-v)
    let μ := volume.restrict (Ioc 0 R)
    let hfin : IsFiniteMeasure μ := by unfold μ; infer_instance
    have H : Tendsto (fun T => ∫ v, F T v ∂μ) atTop (𝓝 (∫ v, G v ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2*sineGapMass R + 1)
      · filter_upwards with T
        have hm : Antitone (F T) := fun _ _ hab =>
          closedCount_mono T (sub_le_sub_left hab _)
        exact hm.measurable.aestronglyMeasurable
      · filter_upwards [(rescaled_box_limits h hq').eventually_lt_const
          (lt_add_one (2*sineGapMass R))] with T ht
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=R))]
          with v hv
        change ‖actualIntervalMean T (-(R-v)) (R-v)‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (closedCount_nonneg T (R-v))]
        exact (closedCount_mono T (sub_le_self R hv.1.le)).trans ht.le
      · exact integrable_const _
      · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=R))]
          with v hv
        exact rescaled_box_limits h (sub_nonneg.mpr hv.2)
    have hv : (∫ v, G v ∂μ) = sineTriangle R := by
      change (∫ v in Ioc 0 R, 2*sineGapMass (R-v)) = _
      rw [← intervalIntegral.integral_of_le hq',
        intervalIntegral.integral_comp_sub_left (fun u => 2*sineGapMass u) R]
      simp [sineTriangle,R]
    rw [hv] at H
    apply H.congr
    intro T
    rw [triangle_eq_integrated_counts, integral_indicator measurableSet_Ioc]
  · intro hv
    exact dyadicGUE2_iff_boxes.mpr (anchored_limits
      (fun _ hr => closedCount_limit_of_variance hv hr))

/-- info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.dyadicGUE2_iff_pcc_and_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicGUE2_iff_pcc_and_ties

/-- info: 'RiemannResearch.Analysis.DyadicAnchoredSinePairs.dyadicGUE2_iff_rationalVarianceLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicGUE2_iff_rationalVarianceLaw

end RiemannResearch.Analysis.DyadicAnchoredSinePairs
