import RiemannResearch.Analysis.RunPrimeTransform
import RiemannResearch.Analysis.PrimeSampling
import RiemannResearch.Analysis.PrimeHeatLaplace
import RiemannResearch.Analysis.PrimeHeatHarmonics
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunRiseArithmetic
import RiemannResearch.Analysis.HeatPrimeInversion
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunRiseRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The sampled prime transform agrees with the truncated readings

Source: PRIME_RISE_GENERATING_FUNCTIONS.md, equations (5) and (8).
The identity is a HasSum statement in the initial punctured disk.
Meromorphicity on the larger disk is separate from absence of poles there.
-/
noncomputable section
open Filter
open scoped Topology ArithmeticFunction NNReal ENNReal
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

private theorem full_prime_split {j : ℕ} (hj : 0 < j) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℕ => primeLog p * ↑(heatWeight t (t/j) (Real.log p)))
      ((runPrimeSum j t + runPrimeTail j t : ℝ) : ℂ) := by
  let F := fun p : ℕ => Real.log p * heatWeight t (t/j) (Real.log p)
  have hf : HasSum (fun p => if p ∈ heatPrimes t then F p else 0) (runPrimeSum j t) := by
    have he : runPrimeSum j t = ∑ p ∈ heatPrimes t, if p ∈ heatPrimes t then F p else 0 :=
      Finset.sum_congr rfl fun _ hp => (if_pos hp).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun p hp => if_neg hp
  have ht' : Summable (runPrimeTailTerm j t) := by
    refine (summable_heatMangoldt t (by positivity : 0 < t / (j:ℝ))).of_nonneg_of_le ?_ ?_
    · intro p
      unfold runPrimeTailTerm
      split
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (heatWeight_nonneg _ _ _)
      · exact le_rfl
    · intro p
      unfold runPrimeTailTerm
      split
      · exact le_rfl
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (heatWeight_nonneg _ _ _)

  apply (Complex.ofRealCLM.hasSum (hf.add ht'.hasSum)).congr_fun
  intro p
  symm
  change (((if p ∈ heatPrimes t then F p else 0) + runPrimeTailTerm j t p : ℝ) : ℂ) = _
  by_cases hp : p.Prime
  · have hk : p ∈ heatPrimes t ↔ Real.log p ≤ 2*t := by
      rw [heatPrimes,Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff (Real.exp_pos _).le,
        Real.log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ) < p)]
      simp [hp,hp.two_le]
    rcases le_or_gt (Real.log p) (2*t) with h|h
    · simp [hk,h,runPrimeTailTerm,not_lt.mpr h,primeLog,hp,F]
    · simp [hk,h,runPrimeTailTerm,not_le.mpr h,primeLog,hp,F,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [primeLog,hp,heatPrimes,runPrimeTailTerm]

def fullSample (j : ℕ) (h a b : ℝ) (r : ℕ) : ℂ :=
  let t := h*((r:ℝ)+a)
  ↑(Real.exp (-(t*b)) * ((runPrimeSum j t + runPrimeTail j t) / runScale j t))

def sampleStep (j : ℕ) (h b : ℝ) := h * (1/2 + 3/(16*(j:ℝ)) - b)

private theorem initial_right {j : ℕ} {h b : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ≠ 0)
    (hg : ‖(Real.exp (sampleStep j h b) : ℂ) * z‖ < 1) :
    1 / 2 + 3 / (16 * (j:ℝ)) < ((b:ℂ) - Complex.log z / h).re := by
  rw [Complex.sub_re,Complex.ofReal_re,Complex.div_ofReal_re,Complex.log_re]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hg
  have hv := (Real.log_lt_log (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz)) hg)
  rw [Real.log_mul (Real.exp_pos _).ne' (norm_pos_iff.mpr hz).ne',
    Real.log_exp,Real.log_one,sampleStep] at hv
  rw [lt_sub_comm,div_lt_iff₀ hh]
  linarith

private theorem lift_identity {j : ℕ} {h : ℝ} (hh : 0 < h)
    (a b : ℝ) {z : ℂ} (hz : z ≠ 0) (r : ℕ) :
    let t := h*((r:ℝ)+a)
    Complex.exp (-(a:ℂ)*Complex.log z) *
      Complex.exp (-(↑(heatOffset j) + ((b:ℂ)-Complex.log z/h))*t) =
    (↑(Real.exp (-(t*b))) : ℂ) / ↑(runScale j t) * z^r := by
  intro t
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hz' : z ^ r = Complex.exp (r * Complex.log z) := by
    rw [Complex.exp_nat_mul,Complex.exp_log hz]
  rw [runScale,hz',Complex.ofReal_exp,Complex.ofReal_exp,
    ← Complex.exp_sub,← Complex.exp_add,← Complex.exp_add]
  unfold t heatOffset
  push_cast
  congr 1
  field_simp
  ring

theorem fullSample_hasSum {j : ℕ} (hj : 0 < j) {h a b : ℝ} (hh : 0 < h)
    (ha : 0 < a) (ha' : a < 1) {z : ℂ} (hz : z ≠ 0)
    (hg : ‖(Real.exp (sampleStep j h b) : ℂ) * z‖ < 1) :
    HasSum (fun r => fullSample j h a b r * z^r)
      (liftedPrimeSum j h a b (Complex.log z) / h) := by
  have hs := full_poisson (by exact_mod_cast hj : 0 < (j:ℝ)) hh ha ha' (initial_right hh hz hg)
  rw [liftedPrimeSum,mul_div_assoc _ _ (h:ℂ)]
  apply (hs.mul_left _).congr_fun
  intro r
  let t := h*((r:ℝ)+a)
  have ht : 0 < t := by unfold t; positivity
  have he := ((full_prime_split hj ht).mul_left
    (Complex.exp (-(↑(heatOffset j) + ((b:ℂ) - Complex.log z/h))*t))).tsum_eq
  have hp : (∑' p, primePoint j h a ((b:ℂ) - Complex.log z/h) p r) =
      Complex.exp (-(↑(heatOffset j) + ((b:ℂ) - Complex.log z/h))*t) *
      ((runPrimeSum j t + runPrimeTail j t : ℝ) : ℂ) := by
    refine Eq.trans (tsum_congr ?_) he
    intro p
    simp only [primePoint,laplaceHeat,t]
    ring
  rw [hp,← mul_assoc]
  have hl := lift_identity (j := j) hh a b hz r
  dsimp only at hl
  unfold t
  rw [hl]
  dsimp only [fullSample]
  push_cast
  ring

private theorem inside_tail {j : ℕ} (hj : 0 < j) {h b : ℝ} (hh : 0 < h) {z : ℂ}
    (hg : ‖(Real.exp (sampleStep j h b) : ℂ) * z‖ < 1) :
    ‖z‖ < Real.exp (h*b) := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hg
  have he : Real.exp (sampleStep j h b) * Real.exp (h*b) ≥ 1 := by
    rw [← Real.exp_add,ge_iff_le,Real.one_le_exp_iff,sampleStep]
    have : 0 < h * (1 / 2 + 3 / (16 * (j:ℝ))) := by positivity
    linarith
  exact lt_of_mul_lt_mul_left (hg.trans_le he) (Real.exp_pos _).le

theorem primeTransform_hasSum {j v : ℕ} (hj : 4 ≤ j) {b : ℝ} {z : ℂ}
    (hz : z ≠ 0) (hg : ‖(Real.exp (mainStep j v b) : ℂ) * z‖ < 1) :
    HasSum (fun r => sampleCoeff j (stride v) (1/2) b r * z^r) (primeTransform j v b z) := by
  have hp : 0 < j := by omega
  have hr := inside_tail (j := j) (b := b) hp (stride_pos v) hg
  apply (primeTransform_iff_full hj hr hg).mpr
  have hs := fullSample_hasSum (b := b) (a := 1/2) hp (stride_pos v)
    (by norm_num) (by norm_num) hz hg
  simpa only [fullSample,fullPrimeCoeff,runCenter_on] using hs

theorem primeTransform_germ {j : ℕ} (hj : 4 ≤ j) (v : ℕ) (b : ℝ) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0,
      HasSum (fun r => sampleCoeff j (stride v) (1/2) b r * z^r) (primeTransform j v b z) := by
  have hc : Continuous (fun z : ℂ => ‖(Real.exp (mainStep j v b) : ℂ) * z‖) := by fun_prop
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hc.continuousAt.eventually (gt_mem_nhds (by simp : ‖(Real.exp (mainStep j v b):ℂ)*0‖ < 1)))]
    with z hz hg
  exact primeTransform_hasSum hj hz hg

def tailSample (j : ℕ) (h a b : ℝ) (r : ℕ) : ℂ :=
  let t := h*((r:ℝ)+a)
  ↑(Real.exp (-(t*b)) * (runPrimeTail j t / runScale j t))

def shiftedPrimeTransform (j : ℕ) (h a b : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (sampleStep j h b * a) : ℂ) /
    (1 - (Real.exp (sampleStep j h b) : ℂ) * z) +
    (FormalMultilinearSeries.ofScalars ℂ (tailSample j h a b)).sum z -
      liftedPrimeSum j h a b (Complex.log z) / h

theorem tailSample_radius {j : ℕ} (hj : 4 ≤ j) {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    ENNReal.ofReal (Real.exp (h*b)) ≤
      (FormalMultilinearSeries.ofScalars ℂ (tailSample j h a b)).radius := by
  let t := fun r : ℕ => h*((r:ℝ)+a)
  have hp : 0 < j := by omega
  have ht : Tendsto t atTop atTop := by
    have he : Tendsto (fun r : ℕ => (r:ℝ)+a) atTop atTop :=
      tendsto_atTop_add_const_right _ a tendsto_natCast_atTop_atTop
    exact he.const_mul_atTop hh
  have hw : Tendsto (fun r => t r / (j:ℝ)) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact ht.atTop_mul_const (by positivity)
  have hv := runPrimeTail_vanishes (j := fun _ => j) (h := t)
    (Eventually.of_forall fun _ => hj) (ht.eventually_gt_atTop 0) hw
  let R : ℝ≥0 := ⟨Real.exp (h*b), (Real.exp_pos _).le⟩
  rw [show ENNReal.ofReal (Real.exp (h*b)) = (R : ℝ≥0∞) by
    exact ENNReal.ofReal_coe_nnreal (p := R)]
  apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
  have hc := (hv.const_mul (Real.exp (-(h*a*b)))).norm
  rw [mul_zero,norm_zero] at hc
  apply hc.congr'
  filter_upwards with r
  rw [FormalMultilinearSeries.ofScalars_norm,tailSample,Complex.norm_real,
    ← Real.norm_of_nonneg (show 0 ≤ (R : ℝ) ^ r by positivity),← norm_mul]
  congr 1
  change _ = Real.exp (-(t r*b)) * (runPrimeTail j (t r) / runScale j (t r)) *
    Real.exp (h*b) ^ r
  rw [← Real.exp_nat_mul,mul_right_comm _ (runPrimeTail j (t r) / runScale j (t r)),
    ← Real.exp_add]
  unfold t
  ring_nf

theorem shiftedPrimeTransform_hasSum {j : ℕ} (hj : 4 ≤ j) {h a b : ℝ} (hh : 0 < h)
    (ha : 0 < a) (ha' : a < 1) {z : ℂ} (hz : z ≠ 0)
    (hg : ‖(Real.exp (sampleStep j h b) : ℂ) * z‖ < 1) :
    HasSum (fun r => sampleCoeff j h a b r * z^r) (shiftedPrimeTransform j h a b z) := by
  have hp : 0 < j := by omega
  have hr := inside_tail hp hh hg
  have hR : z ∈ Metric.eball (0:ℂ)
      (FormalMultilinearSeries.ofScalars ℂ (tailSample j h a b)).radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    exact ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hr).trans_le
      (tailSample_radius hj hh a b)
  have ht := (FormalMultilinearSeries.ofScalars ℂ (tailSample j h a b)).hasSum hR
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] at ht
  have hm := (hasSum_geometric_of_norm_lt_one hg).mul_left
    (Real.exp (sampleStep j h b * a) : ℂ)
  rw [← div_eq_mul_inv] at hm
  apply ((hm.add ht).sub (fullSample_hasSum hp hh ha ha' hz hg)).congr_fun
  intro r
  let t := h*((r:ℝ)+a)
  have he : Real.exp (sampleStep j h b * a) * Real.exp (sampleStep j h b)^r =
      Real.exp (-(t*b)) * (runMain j t / runScale j t) := by
    rw [← Real.exp_nat_mul,← Real.exp_add,runMain,runScale,← Real.exp_sub,← Real.exp_add]
    unfold t sampleStep
    congr 1
    field_simp
    ring
  rw [mul_pow,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_mul,he]
  simp only [sampleCoeff,tailSample,fullSample,t,runReading,runScale]
  push_cast
  ring

/-- Equation (8) with both cutoffs restored. -/
def primeRiseTransform (j v : ℕ) (b : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (b*stride v*(nextShift v-1/2)) : ℂ) *
    shiftedPrimeTransform 4 (nextStride v) (nextShift v) (b*stride v/nextStride v) z -
      primeTransform j v b z

theorem primeRiseTransform_germ {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) (b : ℝ) :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, HasSum (fun r => riseCoeff v b r * z^r)
      (primeRiseTransform j v b z) := by
  have hh : 0 < nextStride v := by unfold nextStride; positivity
  have ha : 0 < nextShift v := by unfold nextShift; positivity
  have ha' : nextShift v < 1 := by
    have he : (1:ℝ) < 2^v := one_lt_pow₀ (by norm_num) hv.ne'
    unfold nextShift
    rw [pow_succ,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
    linarith
  let c := (Real.exp (sampleStep 4 (nextStride v) (b*stride v/nextStride v)) : ℂ)
  have hc : Continuous (fun z : ℂ => ‖c*z‖) := by fun_prop
  have hg : ∀ᶠ z : ℂ in 𝓝 0, ‖c*z‖ < 1 :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hg,
    primeTransform_germ (by omega : 4 ≤ j) v b] with z hz hzg h
  exact two_sample_hasSum hv hj h
    (shiftedPrimeTransform_hasSum le_rfl hh ha ha' hz hzg)

/-- Continuation of (5) on an arbitrary shifted lattice. -/
theorem shiftedPrimeTransform_meromorphic {j : ℕ} (hj : 4 ≤ j) {h : ℝ} (hh : 0 < h)
    (a b : ℝ) {z : ℂ} (hz : z ≠ 0) (hr : ‖z‖ < Real.exp (h*b)) :
    MeromorphicAt (shiftedPrimeTransform j h a b) z := by
  have hp : 0 < j := by omega
  have hm := sampledPrimeSum_meromorphic (by exact_mod_cast hp : (0:ℝ) < j) hh a b hz hr
  have hR : z ∈ Metric.eball (0:ℂ)
      (FormalMultilinearSeries.ofScalars ℂ (tailSample j h a b)).radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    exact ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hr).trans_le
      (tailSample_radius hj hh a b)
  have ht := ((FormalMultilinearSeries.ofScalars ℂ
    (tailSample j h a b)).analyticOnNhd z hR).meromorphicAt
  unfold shiftedPrimeTransform
  apply MeromorphicAt.fun_sub _ (hm.fun_div analyticAt_const.meromorphicAt)
  apply MeromorphicAt.fun_add _ ht
  exact analyticAt_const.meromorphicAt.fun_div
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).meromorphicAt

/-- The change of tilt preserves the continuation disk of the first difference. -/
theorem primeRiseTransform_meromorphic {j v : ℕ} (hj : 4 ≤ j) {b : ℝ} {z : ℂ}
    (hz : z ≠ 0) (hr : ‖z‖ < Real.exp (stride v * b)) :
    MeromorphicAt (primeRiseTransform j v b) z := by
  have hh : 0 < nextStride v := by unfold nextStride; positivity
  have he : nextStride v * (b*stride v/nextStride v) = stride v * b := by field_simp
  have hs := shiftedPrimeTransform_meromorphic (j := 4) le_rfl hh
    (nextShift v) (b*stride v/nextStride v) hz (by rwa [he])
  unfold primeRiseTransform
  apply MeromorphicAt.fun_sub _ (primeTransform_meromorphic hj hz hr)
  exact analyticAt_const.meromorphicAt.fun_mul hs

/-- Fill the logarithmic formula at zero with the actual constant term. -/
private theorem fill_germ {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : ∀ᶠ z : ℂ in 𝓝[≠] 0, HasSum (fun r => c r * z^r) (f z)) :
    HasFPowerSeriesAt (fun z => if z = 0 then c 0 else f z)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  rw [hasFPowerSeriesAt_iff]
  rw [eventually_nhdsWithin_iff] at hf
  filter_upwards [hf] with z hz
  simp only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add]
  by_cases h : z = 0
  · subst z
    rw [if_pos rfl]
    convert! hasSum_single (f := fun r : ℕ => (0:ℂ)^r * c r) 0
      (fun r hr => by rw [zero_pow hr,zero_mul]) using 1
    simp
  · rw [if_neg h]
    exact (hz h).congr_fun fun _ => mul_comm _ _

theorem shiftedPrimeTransform_series {j : ℕ} (hj : 4 ≤ j) {h a : ℝ} (hh : 0 < h)
    (ha : 0 < a) (ha' : a < 1) (b : ℝ) :
    HasFPowerSeriesAt (fun z : ℂ => if z = 0 then sampleCoeff j h a b 0
        else shiftedPrimeTransform j h a b z)
      (FormalMultilinearSeries.ofScalars ℂ (sampleCoeff j h a b)) 0 := by
  apply fill_germ
  let c := (Real.exp (sampleStep j h b) : ℂ)
  have hc : Continuous (fun z : ℂ => ‖c*z‖) := by fun_prop
  have hg : ∀ᶠ z : ℂ in 𝓝 0, ‖c*z‖ < 1 :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hg] with z hz hzg
  exact shiftedPrimeTransform_hasSum hj hh ha ha' hz hzg

theorem primeTransform_series {j : ℕ} (hj : 4 ≤ j) (v : ℕ) (b : ℝ) :
    HasFPowerSeriesAt (fun z : ℂ => if z = 0 then sampleCoeff j (stride v) (1/2) b 0
        else primeTransform j v b z)
      (FormalMultilinearSeries.ofScalars ℂ (sampleCoeff j (stride v) (1/2) b)) 0 :=
  fill_germ (primeTransform_germ hj v b)

theorem primeRiseTransform_series {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) (b : ℝ) :
    HasFPowerSeriesAt (fun z : ℂ => if z = 0 then riseCoeff v b 0
        else primeRiseTransform j v b z)
      (FormalMultilinearSeries.ofScalars ℂ (riseCoeff v b)) 0 :=
  fill_germ (primeRiseTransform_germ hv hj b)

#print axioms primeTransform_series
#print axioms primeRiseTransform_series

#print axioms shiftedPrimeTransform_hasSum
#print axioms primeRiseTransform_germ

#print axioms primeTransform_hasSum
#print axioms primeTransform_germ
end RiemannResearch.Analysis.PrimeRuns
