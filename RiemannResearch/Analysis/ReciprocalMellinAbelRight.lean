import RiemannResearch.Analysis.ReciprocalMellinSides
import RiemannResearch.Analysis.PrimeRectangleRightEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The right edge of the unmarked Abel count
Its cumulative reading is the actual zero-frequency right Landau line.
The cosine projection in the exact split equals Abel summation applied
to this cumulative reading with the lower endpoint retained.
-/
noncomputable section
open MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ReciprocalMellinSides
open ZeroOrdinate ActualZeroOrdinate GaussianFourierEndpoint

private theorem cosineSeries_eq_transform (A T u : ℝ) :
    (∑' n, cosineTerm A T u n) = -(transform rightLogDerivative A T u).re := by
  have hh := rightLandauLine_re_eq A T u
  rw [rightLandauLine_eq_transform] at hh
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
  have he : 0 < Real.exp (3 * u / 2) / (2 * Real.pi) := by positivity
  nlinarith only [hh, he]

def rightDensity (t : ℝ) : ℝ := (rightLogDerivative t).re / (2 * Real.pi)

private theorem density_continuous : Continuous rightDensity :=
  (Complex.continuous_re.comp rightLogDerivative_contDiff.continuous).div_const _

theorem rightCountCosine_eq_density (A T u : ℝ) :
    rightCountCosine A T u = ∫ t in A..T, Real.cos (u * t) * rightDensity t := by
  have hf (v : ℝ) : Continuous (fun t => rightLogDerivative t * GaussianFourierEndpoint.phase v t) :=
    rightLogDerivative_contDiff.continuous.mul (by unfold GaussianFourierEndpoint.phase; fun_prop)
  have hRe (v : ℝ) : (transform rightLogDerivative A T v).re =
      ∫ t in A..T, (rightLogDerivative t * GaussianFourierEndpoint.phase v t).re :=
    (Complex.reCLM.intervalIntegral_comp_comm ((hf v).intervalIntegrable A T)).symm
  have hr (v : ℝ) : IntervalIntegrable (fun t : ℝ => (rightLogDerivative t * GaussianFourierEndpoint.phase v t).re) volume A T :=
    (Complex.continuous_re.comp (hf v)).intervalIntegrable A T
  rw [rightCountCosine, cosineSeries_eq_transform, cosineSeries_eq_transform, hRe, hRe,
    show -( -(∫ t in A..T, (rightLogDerivative t * GaussianFourierEndpoint.phase u t).re) +
      -(∫ t in A..T, (rightLogDerivative t * GaussianFourierEndpoint.phase (-u) t).re)) =
      (∫ t in A..T, (rightLogDerivative t * GaussianFourierEndpoint.phase u t).re) +
      (∫ t in A..T, (rightLogDerivative t * GaussianFourierEndpoint.phase (-u) t).re) by ring,
    ← intervalIntegral.integral_add (hr u) (hr (-u)),
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  simp [rightDensity, GaussianFourierEndpoint.phase, Complex.mul_re, Complex.mul_im,
    Complex.exp_re, Complex.exp_im, neg_mul, Real.cos_neg, Real.sin_neg]
  <;> ring

theorem rightCountCosine_eq_abel (A T u : ℝ) :
    rightCountCosine A T u = (rightLandauLine A T 0).re * Real.cos (u * T) +
      ∫ t in A..T, (rightLandauLine A t 0).re * (u * Real.sin (u * t)) := by
  let F := fun s : ℝ => ∫ t in A..s, rightDensity t
  have hF (s : ℝ) : (rightLandauLine A s 0).re = F s := by
    have hc : rightCountCosine A s 0 = (rightLandauLine A s 0).re := by
      rw [rightCountCosine, rightLandauLine_re_eq]
      simp only [neg_zero, mul_zero, zero_div, Real.exp_zero]
      ring
    rw [← hc, rightCountCosine_eq_density]
    simp [F]
  have hFd (s : ℝ) : HasDerivAt F (rightDensity s) s :=
    intervalIntegral.integral_hasDerivAt_right (density_continuous.intervalIntegrable A s)
      density_continuous.stronglyMeasurable.stronglyMeasurableAtFilter density_continuous.continuousAt
  have hc (s : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (u * t)) (-u * Real.sin (u * s)) s := by
    simpa [Function.comp_def, mul_comm, neg_mul, mul_neg] using
      (Real.hasDerivAt_cos (u * s)).comp s ((hasDerivAt_id s).const_mul u)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := A) (b := T) (fun s _ => hFd s) (fun s _ => hc s)
    (density_continuous.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [show F A = 0 by simp [F], zero_mul, sub_zero] at h
  simp_rw [show ∀ t, F t * (-u * Real.sin (u * t)) = -(F t * (u * Real.sin (u * t))) from fun t => by ring] at h
  rw [intervalIntegral.integral_neg] at h
  simp_rw [hF]
  rw [rightCountCosine_eq_density]
  rw [show (fun t => Real.cos (u * t) * rightDensity t) = (fun t => rightDensity t * Real.cos (u * t)) by funext t; ring]
  linarith only [h]

#print axioms rightCountCosine_eq_abel
end RiemannResearch.Analysis.ReciprocalMellinSides
