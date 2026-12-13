import RiemannResearch.Analysis.PrimeHeatHarmonics
import RiemannResearch.Analysis.RunRiseArithmetic
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Meromorphic transform candidate for the finite prime readings
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, equation (5), with shift one half.
The initial equality for the untruncated prime sum is isolated explicitly.
It is a separate question from meromorphicity of the proposed expression.
-/
noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns

def primeTailSeries (j v : ℕ) (b : ℝ) :=
  FormalMultilinearSeries.ofScalars ℂ (fun r : ℕ =>
    let t := runCenter (runIndex v r)
    ((Real.exp (-(t*b)) * (runPrimeTail j t / runScale j t) : ℝ) : ℂ))

def mainStep (j v : ℕ) (b : ℝ) := stride v * (1/2 + 3/(16*(j:ℝ)) - b)

def fullPrimeCoeff (j v : ℕ) (b : ℝ) (r : ℕ) : ℂ :=
  let t := runCenter (runIndex v r)
  ↑(Real.exp (-(t*b)) * ((runPrimeSum j t + runPrimeTail j t) / runScale j t))

def primeTransform (j v : ℕ) (b : ℝ) (z : ℂ) :=
  (Real.exp (mainStep j v b/2) : ℂ) / (1 - (Real.exp (mainStep j v b) : ℂ) * z)
    + (primeTailSeries j v b).sum z -
      liftedPrimeSum j (stride v) (1/2) b (Complex.log z) / stride v

theorem primeTransform_meromorphic {j v : ℕ} (hj : 4 ≤ j) {b : ℝ} {z : ℂ}
    (hz : z ≠ 0) (hr : ‖z‖ < Real.exp (stride v * b)) :
    MeromorphicAt (primeTransform j v b) z := by
  have hp : 0 < j := by omega
  have hm := sampledPrimeSum_meromorphic (by exact_mod_cast hp : (0:ℝ) < j)
    (stride_pos v) (1/2) b hz hr
  have hR : z ∈ Metric.eball (0:ℂ) (primeTailSeries j v b).radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    exact ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hr).trans_le
      (prime_tail_radius hj v b)
  have ht := ((primeTailSeries j v b).analyticOnNhd z hR).meromorphicAt
  unfold primeTransform
  apply MeromorphicAt.fun_sub _ (hm.fun_div analyticAt_const.meromorphicAt)
  apply MeromorphicAt.fun_add _ ht
  exact analyticAt_const.meromorphicAt.fun_div
    (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)).meromorphicAt

private theorem mainStep_eq {j : ℕ} (hj : 4 ≤ j) (v r : ℕ) (b : ℝ) :
    let t := runCenter (runIndex v r)
    Real.exp (mainStep j v b/2) * Real.exp (mainStep j v b)^r =
      Real.exp (-(t*b)) * (runMain j t / runScale j t) := by
  intro t
  have hp : 0 < j := by omega
  rw [← Real.exp_nat_mul,← Real.exp_add,runMain,runScale,← Real.exp_sub,← Real.exp_add]
  unfold t mainStep
  rw [runCenter_on]
  congr 1
  field_simp
  ring

/-- The remaining initial equality in (5) is precisely the Poisson
summation of the full prime expression on this lattice. -/
theorem primeTransform_iff_full {j v : ℕ} (hj : 4 ≤ j) {b : ℝ} {z : ℂ}
    (hr : ‖z‖ < Real.exp (stride v * b))
    (hg : ‖(Real.exp (mainStep j v b) : ℂ) * z‖ < 1) :
    HasSum (fun r => sampleCoeff j (stride v) (1/2) b r * z^r) (primeTransform j v b z) ↔
      HasSum (fun r => fullPrimeCoeff j v b r * z^r)
        (liftedPrimeSum j (stride v) (1/2) b (Complex.log z) / stride v) := by
  have hR : z ∈ Metric.eball (0:ℂ) (primeTailSeries j v b).radius := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    exact ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hr).trans_le
      (prime_tail_radius hj v b)
  have ht := (primeTailSeries j v b).hasSum hR
  simp only [primeTailSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] at ht
  have hm := (hasSum_geometric_of_norm_lt_one hg).mul_left
    (Real.exp (mainStep j v b/2) : ℂ)
  rw [← div_eq_mul_inv] at hm
  have hc := hm.add ht
  have he (r : ℕ) :
      (Real.exp (mainStep j v b/2) : ℂ) * ((Real.exp (mainStep j v b) : ℂ)*z)^r +
        ((Real.exp (-(runCenter (runIndex v r)*b)) * (runPrimeTail j (runCenter (runIndex v r))
          / runScale j (runCenter (runIndex v r))) : ℝ) : ℂ)*z^r =
      sampleCoeff j (stride v) (1/2) b r*z^r + fullPrimeCoeff j v b r*z^r := by
    rw [mul_pow,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_mul,mainStep_eq hj]
    simp only [sampleCoeff,fullPrimeCoeff,← runCenter_on,runReading,runScale]
    push_cast
    ring
  unfold primeTransform
  constructor
  · intro h
    have hs := hc.sub h
    rw [primeTailSeries, sub_sub_cancel] at hs
    apply hs.congr_fun
    intro r
    rw [he]
    ring
  · intro h
    apply (hc.sub h).congr_fun
    intro r
    rw [he,add_sub_cancel_right]

#print axioms primeTransform_meromorphic
#print axioms primeTransform_iff_full
end RiemannResearch.Analysis.PrimeRuns
