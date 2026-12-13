import RiemannResearch.Analysis.GeometricPoles
import RiemannResearch.Analysis.RunRiseRadius
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# Meromorphic continuation for sampled first differences

Source: user-provided generating-function argument. Both signs of each
frequency occur, and the half-step phases enter the numerator before
cancellation. The continuation agrees with the Taylor series near zero.
-/

noncomputable section
open Filter Zeta23
open scoped Topology ENNReal

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate GeometricPoles

def signedModes (j : ℕ) : Finset (ℂ × Bool) := modes j ×ˢ Finset.univ

def riseExponent (j : ℕ) (b : ℝ) (i : ℂ × Bool) : ℂ :=
  ↑(rate j i.1 - b) + (if i.2 then (freq j i.1 : ℂ) else -(freq j i.1 : ℂ)) * Complex.I

def riseRatio (j v : ℕ) (b : ℝ) (i : ℂ × Bool) : ℂ :=
  Complex.exp (stride v * riseExponent j b i)

def riseAmplitude (j v : ℕ) (b : ℝ) (i : ℂ × Bool) : ℂ :=
  -(zeroMult i.1 : ℂ) * Complex.exp (stride v / 2 * riseExponent j b i)

theorem riseRatio_norm (j v : ℕ) (b : ℝ) (i : ℂ × Bool) :
    ‖riseRatio j v b i‖ = Real.exp (stride v * (rate j i.1 - b)) := by
  unfold riseRatio riseExponent
  split <;> simp [Complex.norm_exp]

private theorem half_step_power (j v r : ℕ) (b : ℝ) (i : ℂ × Bool) :
    riseAmplitude j v b i * riseRatio j v b i ^ r =
      -(zeroMult i.1 : ℂ) * Complex.exp (runCenter (runIndex v r) * riseExponent j b i) := by
  rw [riseAmplitude, riseRatio, mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add, runCenter_on]
  congr 2
  push_cast
  ring

private theorem signed_pair (j : ℕ) (b t : ℝ) (z : ℂ) :
    (∑ e : Bool, -(zeroMult z : ℂ) * Complex.exp (t * riseExponent j b (z,e))) =
      -((Real.exp (t * (rate j z - b)) * wave j t z : ℝ) : ℂ) := by
  rw [Fintype.sum_bool, wave]
  simp only [riseExponent, if_true, Bool.false_eq_true, if_false, Complex.ofReal_mul,
    Complex.ofReal_cos, Complex.ofReal_exp, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    Complex.cos, mul_add, Complex.exp_add, mul_neg, neg_mul]
  ring

def riseError (j v : ℕ) (b : ℝ) (r : ℕ) : ℂ :=
  ↑(Real.exp (-(runCenter (runIndex v r) * b)) *
    (riseAt v r + runTrace j (runCenter (runIndex v r))))

theorem riseCoeff_eq (j v r : ℕ) (b : ℝ) :
    riseCoeff v b r = riseError j v b r +
      ∑ i ∈ signedModes j, riseAmplitude j v b i * riseRatio j v b i ^ r := by
  simp_rw [half_step_power]
  rw [signedModes, Finset.sum_product]
  simp_rw [signed_pair]
  rw [riseCoeff, riseError, mul_add, runTrace_scaled, Complex.ofReal_add,
    Complex.ofReal_sum, Finset.sum_neg_distrib]
  ring

def riseRemainder (j v : ℕ) (b : ℝ) :=
  FormalMultilinearSeries.ofScalars ℂ (riseError j v b)

theorem rise_remainder_radius {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) (b : ℝ) :
    ENNReal.ofReal (Real.exp (stride v * b)) ≤ (riseRemainder j v b).radius := by
  have ht : Tendsto (fun r => Real.exp (-(runCenter (runIndex v r) * 0)) *
      (riseAt v r + runTrace j (runCenter (runIndex v r)))) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_zero, Real.exp_zero, one_mul] using rise_trace_limit hv hj
  have h := rise_radius_lower (b := b) ht
  rw [sub_zero] at h
  unfold riseRemainder riseError
  exact h

def riseContinuation (j v : ℕ) (b : ℝ) : ℂ → ℂ :=
  continuation (signedModes j) (riseAmplitude j v b) (riseRatio j v b)
    (riseRemainder j v b).sum

def riseDisk (v : ℕ) (b : ℝ) :=
  Metric.eball (0 : ℂ) (ENNReal.ofReal (Real.exp (stride v * b)))

private theorem inside_remainder {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b : ℝ} {z : ℂ} (hz : z ∈ riseDisk v b) :
    z ∈ Metric.eball (0 : ℂ) (riseRemainder j v b).radius :=
  lt_of_lt_of_le (Metric.mem_eball.mp hz) (rise_remainder_radius hv hj b)

theorem rise_meromorphic {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) (b : ℝ) :
    MeromorphicOn (riseContinuation j v b) (riseDisk v b) := by
  intro z hz
  exact GeometricPoles.meromorphic _ _ _ _
    (FormalMultilinearSeries.analyticOnNhd _ (inside_remainder hv hj hz))

def aliasAmplitude (j v : ℕ) (b : ℝ) :=
  amplitude (signedModes j) (riseAmplitude j v b) (riseRatio j v b)

theorem rise_pole_test {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b : ℝ} {p : ℂ} (hp : p ∈ riseDisk v b) :
    (aliasAmplitude j v b p = 0 → AnalyticAt ℂ (riseContinuation j v b) p) ∧
    (aliasAmplitude j v b p ≠ 0 → meromorphicOrderAt (riseContinuation j v b) p = -1) :=
  GeometricPoles.cancellation _ _ _ _
    (FormalMultilinearSeries.analyticOnNhd _ (inside_remainder hv hj hp))

/-- Actual power series equality wherever all the geometric expansions converge. -/
theorem rise_generating_hasSum {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) {b : ℝ} {z : ℂ} (hz : z ∈ riseDisk v b)
    (hg : ∀ i ∈ signedModes j, ‖riseRatio j v b i * z‖ < 1) :
    HasSum (fun r => riseCoeff v b r * z ^ r) (riseContinuation j v b z) := by
  have hE := (riseRemainder j v b).hasSum (inside_remainder hv hj hz)
  simp only [riseRemainder, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hE
  have hG := hasSum_sum (s := signedModes j)
    (f := fun i (r : ℕ) => riseAmplitude j v b i * (riseRatio j v b i * z) ^ r)
    (a := fun i => riseAmplitude j v b i / (1 - riseRatio j v b i * z))
    (fun i hi => by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_norm_lt_one (hg i hi)).mul_left _)
  apply (hE.add hG).congr_fun
  intro r
  rw [riseCoeff_eq j, add_mul, Finset.sum_mul]
  simp only [mul_pow, mul_assoc]

theorem rise_generating_germ {v j : ℕ} (hv : 0 < v)
    (hj : 4 + (v + 1).factorization 2 = j) (b : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun r => riseCoeff v b r * z ^ r)
      (riseContinuation j v b z) := by
  have hd : riseDisk v b ∈ 𝓝 (0 : ℂ) :=
    Metric.eball_mem_nhds _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hg : ∀ᶠ z : ℂ in 𝓝 0, ∀ i ∈ signedModes j, ‖riseRatio j v b i * z‖ < 1 := by
    apply (Finset.eventually_all _).mpr
    intro i _
    have hc : Continuous (fun z : ℂ => ‖riseRatio j v b i * z‖) :=
      (continuous_const.mul continuous_id).norm
    exact (hc.tendsto 0).eventually (gt_mem_nhds (by simp))
  filter_upwards [hd,hg] with z hz h
  exact rise_generating_hasSum hv hj hz h

#print axioms riseCoeff_eq
#print axioms rise_remainder_radius
#print axioms rise_meromorphic
#print axioms rise_pole_test
#print axioms rise_generating_germ

end RiemannResearch.Analysis.PrimeRuns
