import RiemannResearch.Analysis.RunThetaIntegral
import RiemannResearch.Analysis.RunRiseLogarithmic
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.RunVerifiedHeight
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunFiniteDifference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two arithmetic descriptions of the rise test
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, equations (8)-(10).
The first identity is purely algebraic. The second uses the established
slope-four limit. The cofinal signed estimate itself is left open.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

def nextStride (v : ℕ) : ℝ :=
  2^(v+1) * (1 + Real.sqrt 2/2)

def nextShift (v : ℕ) : ℝ := 1/2 + 1/2^(v+1)

private theorem successor_factor {v : ℕ} (hv : 0 < v) (r : ℕ) :
    (runIndex v r+1).factorization 2 = 0 := by
  have hd : 2 ∣ runIndex v r := dvd_mul_of_dvd_left (dvd_pow_self 2 hv.ne') _
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

theorem successor_center {v : ℕ} (hv : 0 < v) (r : ℕ) :
    runCenter (runIndex v r+1) = nextStride v * ((r:ℝ) + nextShift v) := by
  rw [runCenter,successor_factor hv,nextStride,nextShift,runIndex,pow_succ]
  push_cast
  field_simp
  ring

private theorem rise_sub {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) (r : ℕ) :
    riseAt v r = runReading 4 (runCenter (runIndex v r+1)) -
      runReading j (runCenter (runIndex v r)) := by
  have ho : runSlope (runIndex v r+1) = 4 := by
    rw [runSlope,successor_factor hv]
    simp
  simp only [riseAt,runDifference,sampled,ho,runSlope_on,hj]

def sampleCoeff (j : ℕ) (h a b : ℝ) (r : ℕ) : ℂ :=
  let t := h * ((r:ℝ)+a)
  ↑(Real.exp (-(t*b)) * runReading j t)

/-- Exact sampling identity, including the change of exponential tilt. -/
theorem two_sample_coeff {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) (b : ℝ) (r : ℕ) :
    riseCoeff v b r = (Real.exp (b*stride v*(nextShift v-1/2)) : ℂ) *
      sampleCoeff 4 (nextStride v) (nextShift v) (b * stride v / nextStride v) r -
      sampleCoeff j (stride v) (1 / 2) b r := by
  have hp : 0 < nextStride v := by unfold nextStride; positivity
  rw [riseCoeff,rise_sub hv hj,successor_center hv,runCenter_on]
  simp only [sampleCoeff,← Complex.ofReal_mul,← Complex.ofReal_sub]
  rw [mul_sub,← mul_assoc,← Real.exp_add]
  congr 3
  field_simp
  ring

theorem two_sample_hasSum {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b : ℝ} {z F G : ℂ}
    (hf : HasSum (fun r => sampleCoeff j (stride v) (1 / 2) b r * z ^ r) F)
    (hg : HasSum (fun r => sampleCoeff 4 (nextStride v) (nextShift v)
      (b * stride v / nextStride v) r * z ^ r) G) :
    HasSum (fun r => riseCoeff v b r * z ^ r)
      (Real.exp (b*stride v*(nextShift v-1/2)) * G - F) := by
  simp only [two_sample_coeff hv hj,sub_mul,mul_assoc]
  exact (hg.mul_left _).sub hf

/-- Signed prime integral divided by exp((A_j+b)t). -/
def thetaTerm (j v : ℕ) (b : ℝ) (r : ℕ) : ℝ :=
  let t := runCenter (runIndex v r)
  signedThetaIntegral j t / Real.exp (t/2+(t/j)/16+t*b)

theorem thetaTerm_eq {j : ℕ} (hj : 0 < j) (v : ℕ) (b : ℝ) (r : ℕ) :
    thetaTerm j v b r = Real.exp (-(runCenter (runIndex v r)*b)) *
      runReading j (runCenter (runIndex v r)) := by
  have ht : 0 < runCenter (runIndex v r) := by
    rw [runCenter_on]
    exact mul_pos (stride_pos _) (by positivity)
  simp only [thetaTerm,signedThetaIntegral_eq hj ht,runReading]
  rw [Real.exp_add (runCenter (runIndex v r)/2+(runCenter (runIndex v r)/j)/16),
    Real.exp_neg]
  ring

theorem theta_iff_term {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b : ℝ} (hb : 0 < b) :
    Tendsto (thetaTerm j v b) atTop (𝓝 0) ↔ Tendsto (riseCoeff v b) atTop (𝓝 0) := by
  have hsucc : Tendsto (fun r => runIndex v r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_succ (runIndex v r)) (runIndex_tendsto v)
  have ha := (prime_limit_of_checked (by norm_num) checkedBelow_evenGrid
    (j := 4) le_rfl (by norm_num)).comp (runCenter_tendsto.comp hsucc)
  have h0 := (runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const hb
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h0).mul ha
  rw [zero_mul] at ht
  have hp : 0 < j := by omega
  constructor
  · intro h
    have hs := ht.sub h
    rw [sub_zero] at hs
    have hc := (Complex.continuous_ofReal.tendsto _).comp hs
    rw [Complex.ofReal_zero] at hc
    apply hc.congr'
    filter_upwards with r
    simp only [Function.comp_apply,riseCoeff,rise_sub hv hj,thetaTerm_eq hp,mul_sub]
  · intro h
    have hr := (Complex.continuous_re.tendsto _).comp h
    rw [Complex.zero_re] at hr
    have hs := ht.sub hr
    rw [sub_zero] at hs
    apply hs.congr'
    filter_upwards with r
    simp only [Function.comp_apply,riseCoeff,Complex.ofReal_re,rise_sub hv hj,thetaTerm_eq hp]
    ring

/-- The remaining estimate is an equivalent arithmetic target. -/
theorem log_theta_iff_RH :
    (∃ᶠ j : ℕ in atTop, ∀ v ∈ logTests j,
      Tendsto (thetaTerm j v (1/(j:ℝ))) atTop (𝓝 0)) ↔ RiemannHypothesis := by
  rw [← sparse_rises_iff_RH]
  apply frequently_congr
  filter_upwards [eventually_ge_atTop 5] with j hj
  have hp : 0 < j := by omega
  have hb : 0 < 1/(j:ℝ) := by positivity
  rw [sparse_rises_iff_rates (by omega : 4 ≤ j) hb.le,← log_term_iff_rates hj hb]
  apply forall_congr' fun v => ?_
  apply forall_congr' fun hv => ?_
  exact theta_iff_term (logTests_spec hj hv).2.1 (logTests_spec hj hv).2.2 hb

/-- The cutoff correction on the original half-step lattice is holomorphic
on the entire disk of interest. This uses only the prime tail majorant. -/
theorem prime_tail_radius {j : ℕ} (hj : 4 ≤ j) (v : ℕ) (b : ℝ) :
    ENNReal.ofReal (Real.exp (stride v * b)) ≤
    (FormalMultilinearSeries.ofScalars ℂ (fun r : ℕ =>
      let t := runCenter (runIndex v r)
      ((Real.exp (-(t*b)) * (runPrimeTail j t / runScale j t) : ℝ) : ℂ))).radius := by
  let t := fun r => runCenter (runIndex v r)
  have hp : 0 < j := by omega
  have ht : Tendsto t atTop atTop := runCenter_tendsto.comp (runIndex_tendsto v)
  have hw : Tendsto (fun r => t r / (j:ℝ)) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact ht.atTop_mul_const (by positivity)
  have h := runPrimeTail_vanishes (j := fun _ => j) (h := t)
    (Eventually.of_forall fun _ => hj) (ht.eventually_gt_atTop 0) hw
  have he : Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * 0)) *
      (runPrimeTail j (t r) / runScale j (t r))) atTop (𝓝 0) := by
    simpa only [mul_zero,neg_zero,Real.exp_zero,one_mul] using h
  have hs := rise_radius_lower (b := b) he
  rw [sub_zero] at hs
  exact hs

#print axioms prime_tail_radius

#print axioms two_sample_hasSum
#print axioms theta_iff_term
#print axioms log_theta_iff_RH
end RiemannResearch.Analysis.PrimeRuns
