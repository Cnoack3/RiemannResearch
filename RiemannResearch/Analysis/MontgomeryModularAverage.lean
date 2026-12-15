import RiemannResearch.Analysis.MontgomeryModularComparison
import RiemannResearch.Analysis.MontgomeryModularMoments
import RiemannResearch.Analysis.MontgomerySampledModularTrace
import RiemannResearch.Analysis.MontgomerySignedDyadicBounds
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryIntegratedGapDensity
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.SignedDyadicComparison
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# An integrated upper test for the bounded modular comparison

A single integral of the positive part can miss individual bad widths.
The signed integral on each initial subinterval still has an upper bound.
Its two endpoints propagate through the established Cesàro step criterion
for the positive-gap conjecture of GLSS, arXiv:2503.15449, Section 4.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate MontgomeryPrimeTrace SignedDyadicComparison

def contrastError (T q : ℝ) :=
  4 * (positiveGapMass T q - sineGapMass q) -
    (positiveGapMass T (2*q) - sineGapMass (2*q))

def meanContrastError (T r : ℝ) :=
  (2/r) * ∫ q in (0:ℝ)..r, contrastError T q

private theorem error_integrable {T : ℝ} (ht : 1 < T) (r : ℝ) :
    IntervalIntegrable (contrastError T) volume 0 r := by
  have hp := positiveGapMass_mono ht
  have hu : Monotone (fun u : ℝ => 2*u) := fun _ _ h =>
    mul_le_mul_of_nonneg_left h (by norm_num)
  exact ((hp.intervalIntegrable.sub sineGapMass_mono.intervalIntegrable).const_mul 4).sub
    ((hp.comp hu).intervalIntegrable.sub (sineGapMass_mono.comp hu).intervalIntegrable)

/-- The shift and the exact zero intensity are removed before integration. -/
theorem meanContrastError_identity {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    meanContrastError T r = integratedGapDeficit T (2*r) - 4*integratedGapDeficit T r := by
  have hp := positiveGapMass_mono ht
  have hu : Monotone (fun u : ℝ => 2*u) := fun _ _ h =>
    mul_le_mul_of_nonneg_left h (by norm_num)
  let f := fun q : ℝ => positiveGapMass T q - sineGapMass q
  have h₁ (x : ℝ) : IntervalIntegrable f volume 0 x :=
    hp.intervalIntegrable.sub sineGapMass_mono.intervalIntegrable
  have h₂ : IntervalIntegrable (fun q => f (2*q)) volume 0 r :=
    (hp.comp hu).intervalIntegrable.sub (sineGapMass_mono.comp hu).intervalIntegrable
  change (2/r) * (∫ q in (0:ℝ)..r, 4*f q - f (2*q)) = _
  rw [intervalIntegral.integral_sub ((h₁ r).const_mul 4) h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f
      (by norm_num : (2:ℝ) ≠ 0),mul_zero,smul_eq_mul]
  unfold f integratedGapDeficit
  rw [intervalIntegral.integral_sub hp.intervalIntegrable sineGapMass_mono.intervalIntegrable,
    intervalIntegral.integral_sub hp.intervalIntegrable sineGapMass_mono.intervalIntegrable]
  field_simp
  ring

theorem positiveGapPCC_iff_meanContrastError :
    PositiveGapPCC ↔ Upper meanContrastError := by
  rw [positiveGapPCC_iff_cesaroStep]
  apply upper_congr
  intro r hr
  have hh := ((cesaroSignedTrace_add_gapDeficit_fixed hr).const_mul 4).sub
    (cesaroSignedTrace_add_gapDeficit_fixed (show 0 < 2*r by positivity))
  rw [mul_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  rw [meanContrastError_identity ht hr]
  unfold step
  ring

def periodExcess (T : ℝ) (m : ℕ) (q : ℝ) :=
  max (rotatedMean T q (periodAngle m) - contrastTarget q) 0

def periodIntegral (T : ℝ) (m : ℕ) (R : ℝ) :=
  ∫ q in (0:ℝ)..R, periodExcess T m q

private theorem periodExcess_integrable {T : ℝ} (ht : 1 < T) (m : ℕ) (R : ℝ) :
    IntervalIntegrable (periodExcess T m) volume 0 R := by
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have hK (i : Copies T) : Monotone (fun q => (clippedOccurrenceCount T q i : ℝ)) := by
    intro a b hab
    apply Nat.cast_le.mpr
    unfold clippedOccurrenceCount
    apply Ncount_mono le_rfl
    exact min_le_min le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right hab hl.le))
  have hu : Monotone (fun u : ℝ => 2*u) := fun _ _ h =>
    mul_le_mul_of_nonneg_left h (by norm_num)
  have hY (i : Copies T) : Measurable (fun q => countContrast T q i) :=
    (measurable_const.add (measurable_const.mul (hK i).measurable)).sub
      ((hK i).comp hu).measurable
  have hone : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 R := intervalIntegrable_const
  have hs (i : Copies T) : IntervalIntegrable
      (fun q => rotatedReadout (periodAngle m) (countContrast T q i)) volume 0 R := by
    have hy : Measurable (fun q => periodAngle m * countContrast T q i) :=
      measurable_const.mul (hY i)
    have hsin : IntervalIntegrable
        (fun q => Real.sin (periodAngle m * countContrast T q i)) volume 0 R := by
      exact hone.mono_fun hy.sin.aestronglyMeasurable
        (Eventually.of_forall fun q => by
          simpa only [Real.norm_eq_abs,abs_one] using
            Real.abs_sin_le_one (periodAngle m * countContrast T q i))
    have hcos : IntervalIntegrable
        (fun q => Real.cos (periodAngle m * countContrast T q i)) volume 0 R := by
      exact hone.mono_fun hy.cos.aestronglyMeasurable
        (Eventually.of_forall fun q => by
          simpa only [Real.norm_eq_abs,abs_one] using
            Real.abs_cos_le_one (periodAngle m * countContrast T q i))
    exact ((hsin.add hcos).sub intervalIntegrable_const).div_const _
  have hm : IntervalIntegrable (fun q => rotatedMean T q (periodAngle m)) volume 0 R :=
    by
      have hs' := IntervalIntegrable.sum (f := fun i q =>
        rotatedReadout (periodAngle m) (countContrast T q i)) Finset.univ (fun i _ => hs i)
      have heq : (fun q => rotatedMean T q (periodAngle m)) = fun q =>
          (∑ i : Copies T, fun x => rotatedReadout (periodAngle m) (countContrast T x i)) q /
            unfoldedCutoff T := by
        funext q
        simp only [rotatedMean, Finset.sum_apply]
      rw [heq]
      exact hs'.div_const _
  have hb : IntervalIntegrable contrastTarget volume 0 R :=
    (intervalIntegrable_const.add (sineGapMass_mono.intervalIntegrable.const_mul 4)).sub
      (sineGapMass_mono.comp hu).intervalIntegrable
  let f := fun q => rotatedMean T q (periodAngle m) - contrastTarget q
  have hf : IntervalIntegrable f volume 0 R := hm.sub hb
  have heq : periodExcess T m = fun q => (f q + |f q|)/2 := by
    funext q
    change max (f q) 0 = _
    rcases le_total 0 (f q) with h|h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  rw [heq]
  exact (hf.add hf.abs).div_const _

theorem integral_contrast_upper {T r R : ℝ} (ht : 1 < T) (hr : 0 < r) (hR : r ≤ R)
    (m : ℕ) (b : ℝ)
    (h : ∀ q : ℝ, 0 < q → q ≤ r → contrastError T q ≤ periodExcess T m q + b) :
    (∫ q in (0:ℝ)..r, contrastError T q) ≤ periodIntegral T m R + r*b := by
  have hi := periodExcess_integrable ht m r
  have hj := periodExcess_integrable ht m R
  have ha : (∫ q in (0:ℝ)..r, contrastError T q) ≤
      ∫ q in (0:ℝ)..r, periodExcess T m q + b := by
    exact intervalIntegral.integral_mono_on_of_le_Ioo hr.le (error_integrable ht r)
      (hi.add intervalIntegrable_const) (fun q hq => h q hq.1 hq.2.le)
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at ha
  apply ha.trans
  refine add_le_add ?_ le_rfl
  unfold periodIntegral
  rw [intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le (hr.le.trans hR)]
  exact setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hr.le.trans hR)).mp hj)
    (Eventually.of_forall (fun _ => le_max_right _ _))
    (show Ioc 0 r ⊆ Ioc 0 R from fun _ hx => ⟨hx.1,hx.2.trans hR⟩).eventuallyLE

/-- PCC gives compact-uniform convergence down to zero by positivity,
including a moving lower endpoint. -/
private theorem uniform_through_zero (h : PositiveGapPCC) {Q ε : ℝ}
    (hQ : 0 < Q) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q →
      |positiveGapMass T q - sineGapMass q| ≤ ε := by
  let a := min Q (ε/2)
  have ha : 0 < a := by unfold a; positivity
  have haQ : a ≤ Q := min_le_left _ _
  have hae : a ≤ ε/2 := min_le_right _ _
  filter_upwards [h a Q ha haQ (ε/2) (half_pos he),eventually_gt_atTop (1:ℝ)]
    with T hu ht
  intro q hq hqQ
  rcases le_total a q with h1|h1
  · exact (hu q ⟨h1,hqQ⟩).trans (half_le_self he.le)
  have hl := sineGapMass_increment_bounds hq.le
  have hb := sineGapMass_increment_bounds ha.le
  rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at hl hb
  apply abs_le.mpr
  constructor
  · linarith only [hl.2,h1,hae,he,positiveGapMass_nonneg ht q]
  · linarith only [hl.1, hb.2, hae, positiveGapMass_mono ht h1,
      (abs_le.mp (hu a ⟨le_rfl,haQ⟩)).2]

theorem PositiveGapPCC.periodIntegral_zero (h : PositiveGapPCC) {Q : ℝ} (hQ : 0 < Q) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ T : ℝ in atTop, periodIntegral T m Q = 0 := by
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [rotatedMean_strict Q, eventually_gt_atTop (0:ℕ)] with m hstrict hm
  have hp := periodAngle_pos hm
  filter_upwards [hstrict,uniform_through_zero h (show 0 < 2*Q by positivity)
    (show 0 < periodAngle m / 128 by positivity),eventually_gt_atTop (1:ℝ),
    hc.eventually_le_const (lt_add_of_pos_right 1 (show 0 < periodAngle m / 128 by positivity))]
    with T hs hu ht hn
  unfold periodIntegral
  rw [intervalIntegral.integral_of_le hQ.le]
  suffices hzero : (∫ q in Ioc (0:ℝ) Q, periodExcess T m q) =
      ∫ _q in Ioc (0:ℝ) Q, (0:ℝ) by simpa using hzero
  apply setIntegral_congr_fun measurableSet_Ioc
  intro q hq
  have ha : 0 < q := hq.1
  have hb : q ≤ Q := hq.2
  have hmean : contrastMean T q ≤ contrastTarget q + periodAngle m/16 := by
    rw [contrastMean_identity ht ha]
    unfold contrastTarget
    linarith only [hp,hn,(abs_le.mp (hu q ha (by linarith))).2,
      (abs_le.mp (hu (2*q) (by positivity) (by linarith))).1]
  exact max_eq_right (sub_nonpos.mpr ((hs q ha hb hmean).le.trans (sub_le_self _ (by positivity))))

/-- One nonnegative integral per scale, allowing exceptional widths.
No prescribed rate of growth of the period relative to the scale is needed. -/
def AveragedPeriodUpper : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m : ℕ, n ≤ m ∧
    ∀ᶠ T : ℝ in atTop, periodIntegral T m n ≤ 1 / (n:ℝ)

theorem PositiveGapPCC.averagedPeriodUpper (h : PositiveGapPCC) : AveragedPeriodUpper := by
  intro n hn
  obtain ⟨m,hm,hu⟩ := ((eventually_ge_atTop n).and
    (h.periodIntegral_zero (show (0:ℝ) < n by positivity))).exists
  refine ⟨m,hm,?_⟩
  filter_upwards [hu] with T ht
  rw [ht]
  positivity

theorem AveragedPeriodUpper.pcc (h : AveragedPeriodUpper) : PositiveGapPCC := by
  apply positiveGapPCC_iff_meanContrastError.mpr
  intro q hq ε he
  have hr : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨C,hC,hb⟩ := rotatedMean_bounds q
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  have hz : Tendsto (fun m => periodAngle m * C) atTop (𝓝 0) := by
    simpa using periodAngle_tendsto.mul_const C
  have hi : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp ((periodAngle_tendsto.eventually_le_const zero_lt_one).and
    (hz.eventually_le_const (show 0 < ε/8 by positivity)))
  obtain ⟨n,hn,h₁,hnq,hnε⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((eventually_ge_atTop n₀).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (q:ℝ)).and
    (hi.eventually_le_const (show 0 < (q:ℝ)*ε/8 by positivity))))).exists
  obtain ⟨m,hm,hu⟩ := h n hn
  obtain ⟨h₂,h₃⟩ := h₀ m (h₁.trans hm)
  filter_upwards [hu,hb,eventually_gt_atTop (1:ℝ),
    hc.eventually_const_le (sub_lt_self 1 (show 0 < ε/16 by positivity))]
    with T hiT hbound ht hnu
  have hh := integral_contrast_upper ht hr hnq m (ε/4) (by
    intro u ha hu
    have hrow := (hbound u ha hu _ (periodAngle_pos (hn.trans_le hm)) h₂).1
    rw [contrastMean_identity ht ha] at hrow
    have hm' : rotatedMean T u (periodAngle m) - contrastTarget u ≤ periodExcess T m u :=
      le_max_left _ _
    unfold contrastTarget at hm'
    unfold contrastError
    linarith only [hm',hnu,hrow,h₃])
  unfold meanContrastError
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hr).mpr
  linarith only [hh,hiT,hnε,mul_pos hr he]

theorem modularResidual_iff_averagedPeriodUpper : ModularResidual ↔ AveragedPeriodUpper :=
  modularResidual_iff_pcc.trans ⟨PositiveGapPCC.averagedPeriodUpper,AveragedPeriodUpper.pcc⟩

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.modularResidual_iff_averagedPeriodUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modularResidual_iff_averagedPeriodUpper

/-- In the negative direction the real part of the character absorbs
the cubic sine error throughout the unit interval. Outside that interval
we use a seventh power, so that large counts can be treated by a moment. -/
private theorem negative_angle_upper {x : ℝ} (hx : 0 ≤ x) :
    x - Real.sin x + Real.cos x - 1 ≤ x^7 := by
  have hs := Real.sin_ge_sub_cube hx
  rcases le_total x 1 with h|h
  · have hx3 : x^3 ≤ x^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x)]
    have hsin : 5*x/6 ≤ Real.sin x := by
      nlinarith only [hs,hx3,mul_le_mul_of_nonneg_left h hx]
    have hs2 := pow_le_pow_left₀ (by positivity) hsin 2
    linarith only [hs, hx3, hs2, Real.sin_sq_add_cos_sq x,
      sq_nonneg (Real.cos x - 1), sq_nonneg x, pow_nonneg hx 7]
  · have hp : x^3 ≤ x^7 := by
      calc
        _ = x^3 * 1 := (mul_one _).symm
        _ ≤ x^3 * x^4 := mul_le_mul_of_nonneg_left (one_le_pow₀ h) (by positivity)
        _ = _ := by ring
    linarith only [hp, hs, Real.cos_le_one x, pow_nonneg hx 3]

private theorem rotatedReadout_le_count {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rotatedReadout t (2+4*a-b) ≤ (2+4*a-b) + t^6 * b^7 := by
  let y := 2+4*a-b
  change rotatedReadout t y ≤ y + t^6*b^7
  unfold rotatedReadout
  apply (div_le_iff₀ ht).mpr
  rcases le_total 0 y with h|h
  · linarith only [Real.sin_le (mul_nonneg ht.le h), Real.cos_le_one (t*y),
      mul_nonneg (pow_nonneg ht.le 7) (pow_nonneg hb 7)]
  · have hy : 0 ≤ -(t*y) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le h)
    have hs := negative_angle_upper hy
    rw [Real.sin_neg,Real.cos_neg] at hs
    have hle : -(t*y) ≤ t*b := by
      rw [← mul_neg]
      apply mul_le_mul_of_nonneg_left _ ht.le
      unfold y
      linarith only [ha]
    linarith only [hs,pow_le_pow_left₀ hy hle 7]

/-- A prescribed cubic period costs at most O(n⁻⁴) on the upper side.
The height threshold is independent of both n and q. -/
theorem rotatedMean_cubic_period :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, 0 < n → ∀ q : ℝ, 0 < q → q ≤ n →
      rotatedMean T q (periodAngle (n^3)) ≤ contrastMean T q + C/(n:ℝ)^4 := by
  obtain ⟨A,hA,h⟩ := clippedOccurrenceCount_uniform 7 (by norm_num)
  let B := 1 + (2*Real.pi*2)^2
  refine ⟨(2*Real.pi)^6 * (B^7*A), by unfold B; positivity, ?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T hh ht
  intro n hn q hq hu
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hn0 : (0:ℝ) < n := by positivity
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  let t := periodAngle (n^3)
  have hp : 0 < t := periodAngle_pos (by positivity)
  let b := fun i : Copies T => (clippedOccurrenceCount T (2*q) i : ℝ)
  have hs : (∑ i : Copies T, rotatedReadout t (countContrast T q i)) ≤
      ∑ i : Copies T, (countContrast T q i + t^6 * b i ^ 7) := by
    apply Finset.sum_le_sum
    intro i _
    exact rotatedReadout_le_count hp (Nat.cast_nonneg (clippedOccurrenceCount T q i))
      (Nat.cast_nonneg (clippedOccurrenceCount T (2*q) i))
  apply (div_le_div_of_nonneg_right hs hd.le).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc (t^6)]
  refine add_le_add le_rfl ?_
  have hx : 1+(2*Real.pi*(2*(n:ℝ)))^2 ≤ B*(n:ℝ)^2 := by
    unfold B
    linarith only [pow_le_pow_left₀ zero_le_one hn' 2]
  have hm := (hh (2*(n:ℝ)) (2*q) (by positivity) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx 7) hA)
  apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ t^6 by positivity)).trans_eq
  unfold t periodAngle
  push_cast
  field_simp <;> ring

/-- The period can be prescribed, and an unbounded subsequence of scales
suffices. The height limit always comes first. -/
def PrescribedPeriodUpper : Prop :=
  ∃ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, periodIntegral T (n^3) n ≤ 1 / (n:ℝ)

theorem PrescribedPeriodUpper.averaged (h : PrescribedPeriodUpper) : AveragedPeriodUpper := by
  intro n hn
  obtain ⟨k,hu,hk⟩ := (h.and_eventually (eventually_ge_atTop n)).exists
  have hk0 : 1 ≤ k := hn.trans_le hk
  have hkk : k ≤ k^3 := by
    calc
      _ = k * 1 := (mul_one _).symm
      _ ≤ k * k^2 := Nat.mul_le_mul_left _ (one_le_pow₀ hk0)
      _ = _ := by ring
  refine ⟨k^3,hk.trans hkk,?_⟩
  filter_upwards [hu,eventually_gt_atTop (1:ℝ)] with T hh ht
  have hn' : (0:ℝ) < n := by positivity
  have hnk : (n:ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ (hh.trans (one_div_le_one_div_of_le hn' hnk))
  have hrs := hn'.le.trans hnk
  unfold periodIntegral
  rw [intervalIntegral.integral_of_le hn'.le,intervalIntegral.integral_of_le hrs]
  exact setIntegral_mono_set
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mp (periodExcess_integrable ht _ _))
    (Eventually.of_forall (fun _ => le_max_right _ _))
    (show Ioc (0:ℝ) (n:ℝ) ⊆ Ioc 0 (k:ℝ) from fun _ hx => ⟨hx.1,hx.2.trans hnk⟩).eventuallyLE

theorem PositiveGapPCC.prescribed (h : PositiveGapPCC) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, periodIntegral T (n^3) n ≤ 1 / (n:ℝ) := by
  obtain ⟨C,hc,hs⟩ := rotatedMean_cubic_period
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*C)] with n hn hC
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hn0 : (0:ℝ) < n := by positivity
  let ε := 1/(n:ℝ)^2
  have he : 0 < ε := by unfold ε; positivity
  have hd : 0 < ε/16 := by positivity
  have hsmall : C/(n:ℝ)^4 ≤ ε/2 := by
    have hsq : 2*C ≤ (n:ℝ)^2 := hC.trans (by nlinarith)
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (n:ℝ)^2/2 := by linarith only [hsq]
      _ = _ := by unfold ε; field_simp
  have hcnt : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [hs,uniform_through_zero h (show 0 < 2*(n:ℝ) by positivity) hd,
    hcnt.eventually_le_const (lt_add_of_pos_right 1 hd),eventually_gt_atTop (1:ℝ)]
    with T hrot hu hnu ht
  unfold periodIntegral
  apply le_trans (b := ∫ _q in (0:ℝ)..(n:ℝ), ε)
  · apply intervalIntegral.integral_mono_on_of_le_Ioo hn0.le (periodExcess_integrable ht _ _)
      intervalIntegrable_const
    intro q hq
    have ha : 0 < q := hq.1
    have hb : q ≤ (n:ℝ) := hq.2.le
    have H := hrot n hn q ha hb
    rw [contrastMean_identity ht ha] at H
    apply max_le _ he.le
    unfold contrastTarget
    linarith only [H,hnu,hsmall,he,(abs_le.mp (hu q ha (by linarith))).2,
      (abs_le.mp (hu (2*q) (by positivity) (by linarith))).1]
  · rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact le_of_eq (by unfold ε; field_simp)

theorem modularResidual_iff_prescribed : ModularResidual ↔ PrescribedPeriodUpper :=
  modularResidual_iff_pcc.trans
    ⟨fun h => h.prescribed.frequently, fun h => h.averaged.pcc⟩

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.modularResidual_iff_prescribed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modularResidual_iff_prescribed

end RiemannResearch.Analysis.MontgomeryPositiveGap
