import RiemannResearch.Analysis.SineFredholmSurvival
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity

/-!
# Reduced Palm repulsion and the derivative of the ordinary sine determinant

Source: C. Noack, A Conditional Proof of the Riemann Hypothesis via the
Airy Sheet, Proposition 12. The derivative asymptotic is for the Fredholm
series itself. The all-width bound below is for a count with the specified
determinantal factorial moments. No zeta spacing law is assumed or inferred.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open SinePalmGapBlockSieve MontgomeryPositiveGap

theorem cdf_eq_one_add_deriv {s : ℝ} (hs : 0 < s) :
    palmFirstGapCDF s = 1 + deriv sineFredholmVoid s := by
  rw [palmFirstGapCDF, ← sineFredholmVoid_deriv hs, sub_neg_eq_add]

theorem derivative_cubic_error {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hp : Real.pi * s ≤ 1) :
    |1 + deriv sineFredholmVoid s - (Real.pi ^ 2 / 9) * s ^ 3| ≤
      (2 * Real.pi ^ 4 / 225 +
        (Real.pi ^ 2 / 3) ^ 2 * Real.exp (Real.pi ^ 2 / 3)) * s ^ 5 := by
  rw [← cdf_eq_one_add_deriv hs]
  exact palmFirstGapCDF_cubic_error hs hs₁ hp

theorem derivative_cubic_limit :
    Tendsto (fun s => (1 + deriv sineFredholmVoid s) / s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 9)) := by
  refine palmFirstGapCDF_div_cube_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [cdf_eq_one_add_deriv (show 0 < s from hs)]

theorem probability_le_mean_count {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : Ω → ℕ) (hn : Measurable n)
    (hi : Integrable (fun w => (n w : ℝ)) μ) :
    1 - μ.real {w | n w = 0} ≤ ∫ w, (n w : ℝ) ∂μ := by
  classical
  let W := {w | n w = 0}
  have hw : MeasurableSet W := hn (measurableSet_singleton (0 : ℕ))
  have hI : Integrable (W.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ) (μ := μ)).indicator hw
  apply sub_le_iff_le_add.mpr
  rw [← integral_indicator_one hw, ← integral_add hi hI]
  have hu : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by simp
  conv_lhs => rw [← hu]
  refine integral_mono (integrable_const _) (hi.add hI) ?_
  intro w
  by_cases h : n w = 0
  · simp [W,h]
  · have hp : (1 : ℝ) ≤ (n w : ℝ) := by exact_mod_cast (show 1 ≤ n w by omega)
    simpa [W,h] using hp

theorem model_cdf_le_cubic {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : Ω → ℕ) (hn : Measurable n)
    {s : ℝ} (hs : 0 ≤ s)
    (hi : ∀ k, Integrable (fun w => ((n w).choose k : ℝ)) μ)
    (hm : ∀ k, (∫ w, ((n w).choose k : ℝ) ∂μ) = palmWindowMoment 0 s k) :
    palmFirstGapCDF s ≤ (Real.pi ^ 2 / 9) * s ^ 3 := by
  rw [palmFirstGapCDF,palmTwoGapVoid_eq_empty_probability μ n hn le_rfl hs hi hm]
  have hi' : Integrable (fun w => (n w : ℝ)) μ := by simpa using hi 1
  have hmean : (∫ w, (n w : ℝ) ∂μ) = sineGapMass s := by
    have h := hm 1
    rw [palmWindowMoment_one le_rfl hs] at h
    simpa [sineGapMass] using h
  exact (probability_le_mean_count μ n hn hi').trans
    (hmean.le.trans (ActualZeroOrdinate.sineGapMass_le_cubic hs))

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.cdf_eq_one_add_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cdf_eq_one_add_deriv
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.derivative_cubic_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms derivative_cubic_error
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.derivative_cubic_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms derivative_cubic_limit
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.probability_le_mean_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms probability_le_mean_count
/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.model_cdf_le_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms model_cdf_le_cubic

end RiemannResearch.Analysis.PrimeCountingWindow
