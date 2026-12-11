import RiemannResearch.Analysis.IndexedStopGapCondition
import RiemannResearch.Analysis.SignedCoverageRanks
import RiemannResearch.Analysis.SinePalmCoverageLoss
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.UniformLabelLimits

/-!
# The integrated sine–Palm coverage law determines the successor distribution

This is the one-dimensional put-spread inversion of `IndexedStopGapCondition`
applied to the actual dyadic label law. The signed detector omits the outgoing
gap and differs from a put mean by exactly the last-label correction.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators BoundedContinuousFunction
namespace RiemannResearch.Analysis.SignedCoverageRanks

open ActualZeroOrdinate AriasRodgersHeight AriasRodgersSpacing MontgomeryPositiveGap
open ThreePrimeFirstGap SignedCoverageTail SignedOccurrenceSlidingDetector
open SinePalmGapBlockSieve DyadicFirstGapContour JointStopLossRamps

private def putTest (q : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    (⟨fun x : ℝ => max (q - max x 0) 0, by fun_prop⟩ : C(ℝ, ℝ)) (max q 0) (by
      intro x y
      have hb (z : ℝ) : max (q - max z 0) 0 ≤ max q 0 :=
        max_le_max (sub_le_self _ (le_max_right _ _)) le_rfl
      change |max (q - max x 0) 0 - max (q - max y 0) 0| ≤ max q 0
      rw [abs_le]
      constructor <;> linarith only [hb x, hb y, le_max_right (q-max x 0) 0,
        le_max_right (q-max y 0) 0])

private def putMean (q : ℝ) (Q : ProbabilityMeasure ℝ) : ℝ := ∫ x, putTest q x ∂Q

private theorem putMean_div (q : ℝ) (Q : ProbabilityMeasure ℝ) :
    putMean q Q / q = ∫ x, max (q - max x 0) 0 / q ∂Q := by
  change (∫ x, max (q - max x 0) 0 ∂Q) / q = _
  simp only [div_eq_mul_inv, integral_mul_const]

private def liftGap (x : ℝ) : Fin 1 → ℝ := fun _ => max x 0
private theorem liftGap_continuous : Continuous liftGap := by unfold liftGap; fun_prop
private def lifted (Q : ProbabilityMeasure ℝ) : ProbabilityMeasure (Fin 1 → ℝ) :=
  Q.map liftGap_continuous.measurable.aemeasurable

private theorem joint_lifted (q : Fin 1 → ℝ) {h : ℝ} (hh : 0 < h) (Q : ProbabilityMeasure ℝ) :
    (∫ x, joint q h x ∂(lifted Q)) = (putMean (q 0 + h) Q - putMean (q 0) Q) / h := by
  have hi (a : ℝ) : Integrable (putTest a) (Q : Measure ℝ) := by
    apply (integrable_const (μ := (Q : Measure ℝ)) (max a 0)).mono'
      (putTest a).continuous.aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖max (a - max x 0) 0‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (le_max_right _ _)) le_rfl
  have hc : Continuous (joint q h) := (jointBCF q hh).continuous
  rw [lifted, ProbabilityMeasure.toMeasure_map,
    integral_map liftGap_continuous.measurable.aemeasurable hc.aestronglyMeasurable,
    putMean, putMean, ← integral_sub (hi _) (hi _)]
  simp only [joint, Fin.prod_univ_one, ramp, liftGap, div_eq_mul_inv, integral_mul_const]
  rfl

private theorem dyadic_uniform (T : ℝ) :
    dyadicLaw T = UniformLabels.law (Ncount T (2*T)) (fun i => gap T (Ncount 0 T + i)) := by
  unfold dyadicLaw dyadicGapPairLaw
  exact UniformLabels.map_law _ _ continuous_snd.measurable

private theorem gap_pos_part {T : ℝ} (ht : 1 < T) (j : ℕ) : max (gap T j) 0 = gap T j := by
  have hm : Monotone ordinate := fun i k hik =>
    (ordinate_le_iff_count i _).mpr (hik.trans_lt ((ordinate_le_iff_count k _).mp le_rfl))
  exact max_eq_left (mul_nonneg (DyadicAnchoredSinePairs.scale_pos ht).le
    (sub_nonneg.mpr (hm (Nat.le_succ j))))

private theorem dyadic_of_putMean {P : ProbabilityMeasure (ℕ → ℝ)} (hP : SinePalmForwardLaw P)
    (hp : ∀ q : ℝ, 0 < q → Tendsto (fun T => putMean q (dyadicLaw T)) atTop
      (𝓝 (putMean q (firstPalmLaw P)))) :
    Tendsto dyadicLaw atTop (𝓝 (firstPalmLaw P)) := by
  have hall (q : ℝ) : Tendsto (fun T => putMean q (dyadicLaw T)) atTop
      (𝓝 (putMean q (firstPalmLaw P))) := by
    by_cases hq : 0 < q
    · exact hp _ hq
    have hz (Q : ProbabilityMeasure ℝ) : putMean q Q = 0 := by
      have he (x : ℝ) : putTest q x = 0 :=
        max_eq_right (sub_nonpos.mpr ((le_of_not_gt hq).trans (le_max_right x 0)))
      simp [putMean, he]
    simp only [hz]
    exact tendsto_const_nhds
  have hl : Tendsto (fun T => lifted (dyadicLaw T)) atTop (𝓝 (lifted (firstPalmLaw P))) := by
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro t ht
    apply (tendsto_iff_joint_put_means _ _).mpr
    intro q h hh
    simp only [Function.comp_apply, joint_lifted q hh]
    exact (((hall _).comp ht).sub ((hall _).comp ht)).div_const h
  have hc : Continuous (fun y : Fin 1 → ℝ => y 0) := continuous_apply 0
  have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl hc
  have he : (lifted (firstPalmLaw P)).map hc.measurable.aemeasurable = firstPalmLaw P := by
    apply Subtype.ext
    change Measure.map (fun y : Fin 1 → ℝ => y 0)
      (Measure.map liftGap (firstPalmLaw P : Measure ℝ)) = _
    rw [Measure.map_map hc.measurable liftGap_continuous.measurable]
    have hn : ∀ᵐ x ∂(firstPalmLaw P : Measure ℝ), x ∉ Iic (0:ℝ) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using firstPalmLaw_Iic_zero hP
    have hi : ((fun y : Fin 1 → ℝ => y 0) ∘ liftGap) =ᵐ[(firstPalmLaw P : Measure ℝ)] id :=
      hn.mono fun _ h => max_eq_left (lt_of_not_ge h).le
    rw [Measure.map_congr hi, Measure.map_id]
    rfl
  rw [he] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  rw [lifted, dyadic_uniform, UniformLabels.map_law _ _ liftGap_continuous.measurable,
    UniformLabels.map_law _ _ hc.measurable]
  simp only [liftGap, gap_pos_part ht]

private theorem gap_sample_size :
    Tendsto (fun T : ℝ => (Ncount T (2*T) : ℝ)) atTop atTop := by
  obtain ⟨c,_,hc,_,hb⟩ := DyadicZeroWasserstein.dyadic_mass_bounds
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hb, eventually_ge_atTop (b/c), eventually_ge_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hd ht h0 hl
  have he : b ≤ c * T := by linarith only [(div_le_iff₀ hc).mp ht]
  exact he.trans ((le_mul_of_one_le_right (mul_nonneg hc.le h0) hl).trans hd.1)

private theorem signed_put_error {A q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hq : 0 < q) :
    Tendsto (fun T => putMean q (dyadicLaw T) / q -
      coverageLoss A T (2*T) (q / unfoldingScale T) / (Ncount T (2*T) : ℝ)) atTop (𝓝 0) := by
  have hi := (tendsto_const_nhds (x := (1:ℝ))).div_atTop gap_sample_size
  have he : ∀ᶠ T : ℝ in atTop, putMean q (dyadicLaw T) / q -
      coverageLoss A T (2*T) (q / unfoldingScale T) / (Ncount T (2*T) : ℝ) =
        shortfall q (gap T (Ncount 0 (2*T) - 1)) / (Ncount T (2*T) : ℝ) := by
    filter_upwards [eventually_gt_atTop (1:ℝ), gap_sample_size.eventually_gt_atTop 0]
      with T ht hpos
    have hn : 0 < Ncount T (2*T) := by exact_mod_cast hpos
    have h0 := (zero_lt_one.trans ht).le
    have hc := Ncount_add (a := 0) (b := T) h0 (show T ≤ 2*T by linarith)
    have hmean : putMean q (dyadicLaw T) / q =
        (∑ j ∈ dyadicGapStarts T, shortfall q (gap T j)) / (Ncount T (2*T) : ℝ) := by
      rw [putMean_div, dyadic_uniform, UniformLabels.integral_law _ hn _ _ (by fun_prop),
        dyadicGapStarts, Finset.sum_Ico_eq_sub _ (Ncount_mono le_rfl (by linarith : T ≤ 2*T)),
        hc, Finset.sum_range_add, add_sub_cancel_left]
      simp only [gap_pos_part ht, shortfall]
    rw [hmean, global_eq_internal_add_last ht hn, add_div,
      coverageLoss_eq_internalRoots hA hb ht hq, add_sub_cancel_left]
  apply squeeze_zero' _ _ hi
  · filter_upwards [he, eventually_gt_atTop (1:ℝ)] with T h ht
    rw [h]
    exact (last_correction_bounds ht hq _).1
  · filter_upwards [he, eventually_gt_atTop (1:ℝ)] with T h ht
    rw [h]
    exact (last_correction_bounds ht hq _).2

/-- The fixed-width stop-loss target is equivalent to the full successor law.
The law includes repeated ordinates and the global last successor. -/
theorem dyadic_sinePalm_iff_signedCoverage {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {P : ProbabilityMeasure (ℕ → ℝ)} (hP : SinePalmForwardLaw P) :
    Tendsto dyadicLaw atTop (𝓝 (firstPalmLaw P)) ↔
      ∀ q : ℝ, 0 < q → Tendsto (fun T => coverageLoss A T (2*T) (q / unfoldingScale T) /
        (Ncount T (2*T) : ℝ)) atTop (𝓝 (palmCoverageLoss q)) := by
  have hmodel (q : ℝ) (hq : 0 < q) :
      palmCoverageLoss q = putMean q (firstPalmLaw P) / q :=
    (palmCoverageLoss_eq_expected_shortfall hP hq).trans (putMean_div _ _).symm
  constructor
  · intro h q hq
    rw [hmodel q hq]
    have hw : Tendsto (fun T => putMean q (dyadicLaw T)) atTop
        (𝓝 (putMean q (firstPalmLaw P))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp h (putTest q)
    simpa only [sub_sub_cancel, sub_zero] using
      (hw.div_const q).sub (signed_put_error hA hb hq)
  · intro h
    apply dyadic_of_putMean hP
    intro q hq
    have hl := h q hq
    rw [hmodel q hq] at hl
    simpa only [sub_add_cancel, zero_add, div_mul_cancel₀ _ hq.ne'] using
      ((signed_put_error hA hb hq).add hl).mul_const q

private theorem putMean_bounds (Q : ProbabilityMeasure ℝ) {a b : ℝ} (hab : a ≤ b) :
    putMean a Q ≤ putMean b Q ∧ putMean b Q ≤ putMean a Q + (b-a) := by
  have hi (s : ℝ) : Integrable (putTest s) (Q : Measure ℝ) := by
    apply (integrable_const (μ := (Q : Measure ℝ)) (max s 0)).mono'
      (putTest s).continuous.aestronglyMeasurable
    apply ae_of_all
    intro x
    change ‖max (s - max x 0) 0‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (le_max_right _ _)) le_rfl
  constructor
  · exact integral_mono (hi a) (hi b) (fun x =>
      max_le_max (sub_le_sub_right hab (max x 0)) le_rfl)
  · have h : ∀ x : ℝ, putTest b x ≤ putTest a x + (b-a) := by
      intro x
      change max (b - max x 0) 0 ≤ max (a - max x 0) 0 + (b-a)
      apply max_le
      · linarith only [le_max_left (a-max x 0) 0]
      · exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr hab)
    have hle := integral_mono (hi b) ((hi a).add (integrable_const (b-a))) h
    simp only [Pi.add_apply] at hle
    rw [integral_add (hi _) (integrable_const _)] at hle
    simpa [putMean] using hle

/-- Positive rational strikes already determine the entire weak limit.
The put values at intermediate strikes are squeezed between nearby rational
ones using monotonicity and a uniform Lipschitz bound. -/
theorem dyadic_sinePalm_iff_rationalCoverage {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {P : ProbabilityMeasure (ℕ → ℝ)} (hP : SinePalmForwardLaw P) :
    Tendsto dyadicLaw atTop (𝓝 (firstPalmLaw P)) ↔
      ∀ q : ℚ, 0 < (q : ℝ) → Tendsto
        (fun T => coverageLoss A T (2*T) ((q : ℝ) / unfoldingScale T) /
          (Ncount T (2*T) : ℝ)) atTop (𝓝 (palmCoverageLoss (q : ℝ))) := by
  constructor
  · intro h q hq
    exact (dyadic_sinePalm_iff_signedCoverage hA hb hP).mp h _ hq
  · intro h
    have hr (q : ℚ) (hq : 0 < (q : ℝ)) :
        Tendsto (fun T => putMean (q : ℝ) (dyadicLaw T)) atTop
          (𝓝 (putMean (q : ℝ) (firstPalmLaw P))) := by
      have hl := h q hq
      rw [palmCoverageLoss_eq_expected_shortfall hP hq, ← putMean_div] at hl
      simpa only [sub_add_cancel, zero_add, div_mul_cancel₀ _ hq.ne'] using
        ((signed_put_error hA hb hq).add hl).mul_const (q : ℝ)
    apply dyadic_of_putMean hP
    intro q hq
    apply tendsto_order.mpr
    constructor
    · intro b hb'
      obtain ⟨r, hrl, hru⟩ := exists_rat_btwn
        (show max 0 (q + b - putMean q (firstPalmLaw P)) < q from max_lt hq (by linarith))
      obtain ⟨hrp, hrb⟩ := max_lt_iff.mp hrl
      have hlt : b < putMean (r : ℝ) (firstPalmLaw P) := by
        linarith only [hrb, (putMean_bounds (firstPalmLaw P) hru.le).2]
      filter_upwards [(hr r hrp).eventually_const_lt hlt] with T ht
      exact ht.trans_le (putMean_bounds (dyadicLaw T) hru.le).1
    · intro b hb'
      obtain ⟨r, hrl, hru⟩ := exists_rat_btwn
        (show q < q + b - putMean q (firstPalmLaw P) by linarith)
      have hlt : putMean (r : ℝ) (firstPalmLaw P) < b := by
        linarith only [hru, (putMean_bounds (firstPalmLaw P) hrl.le).2]
      filter_upwards [(hr r (hq.trans hrl)).eventually_lt_const hlt] with T ht
      exact (putMean_bounds (dyadicLaw T) hrl.le).1.trans_lt ht

end RiemannResearch.Analysis.SignedCoverageRanks
