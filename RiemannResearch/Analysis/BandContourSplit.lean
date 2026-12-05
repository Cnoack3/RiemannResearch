/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandContour
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Separating the horizontal contour from the smooth edges

Abel summation of the signed counting identity separates the Fourier
amplitude into the transform of the inclusive horizontal contour, the
gamma transform, and the transform of the real logarithmic derivative
on the right edge. The endpoints are 1 and T throughout. The constant
of integration cancels before the frequency norm is taken.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy PrimeCountingWindow ZeroOrdinate
  IntegratedCountingPairing

theorem ordinateAbelAmplitude_sub {T u : ℝ} {P Q : ℝ → ℝ}
    (hp : IntervalIntegrable (fun t => (P t:ℂ) * ordinateWaveDerivative u t) volume 1 T)
    (hq : IntervalIntegrable (fun t => (Q t:ℂ) * ordinateWaveDerivative u t) volume 1 T) :
    ordinateAbelAmplitude (fun t => P t - Q t) T u =
      ordinateAbelAmplitude P T u - ordinateAbelAmplitude Q T u := by
  unfold ordinateAbelAmplitude abelPairing
  simp only [Complex.ofReal_sub, sub_mul]
  rw [intervalIntegral.integral_sub hp hq]
  ring

private theorem contour_phase_continuous (u : ℝ) : Continuous (ZeroOrdinate.phase u) := by
  unfold ZeroOrdinate.phase
  fun_prop

/-- The pairing of a primitive against the oscillation is the ordinary transform
of its density. -/
theorem ordinateAbelAmplitude_of_deriv {P D : ℝ → ℝ}
    (h : ∀ t, HasDerivAt P (D t) t) (hD : Continuous D) (T u : ℝ) :
    ordinateAbelAmplitude P T u = ∫ t in (1:ℝ)..T, ZeroOrdinate.phase u t * (D t : ℂ) := by
  have hp : Continuous P := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hd (t : ℝ) : HasDerivAt (fun x => (P x:ℂ)) (D t : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h t)
  have h₁ : IntervalIntegrable (fun t => ZeroOrdinate.phase u t * (D t : ℂ)) volume 1 T :=
    ((contour_phase_continuous u).mul (Complex.continuous_ofReal.comp hD)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => (P t:ℂ) * ordinateWaveDerivative u t) volume 1 T :=
    ((Complex.continuous_ofReal.comp hp).mul
      (continuous_ordinateWaveDerivative u)).intervalIntegrable _ _
  have hprod (t : ℝ) : HasDerivAt (fun x => (P x:ℂ) * ZeroOrdinate.phase u x)
      (ZeroOrdinate.phase u t * (D t:ℂ) + (P t:ℂ) * ordinateWaveDerivative u t) t := by
    rw [mul_comm (ZeroOrdinate.phase u t)]
    exact (hd t).mul (hasDerivAt_ordinateWave u t)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod t) (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂] at he
  unfold ordinateAbelAmplitude abelPairing
  dsimp only at he ⊢
  rw [← he, add_sub_cancel_right]

/-- Smooth part of the folded contour. -/
def bandBulkDensity (t : ℝ) := mu t + (rightLogDerivative t).re / Real.pi

theorem continuous_bandBulkDensity : Continuous bandBulkDensity :=
  (RvM.mu_continuous gammaFacts).add
    ((Complex.continuous_re.comp rightLogDerivative_contDiff.continuous).div_const _)

theorem integral_bandBulkDensity (a b : ℝ) :
    (∫ t in a..b, bandBulkDensity t) = smoothCount b - smoothCount a +
      2 * (rightLandauLine a b 0).re := by
  have hr := rightLogDerivative_contDiff.continuous
  have hc : Continuous (fun t => (rightLogDerivative t).re / Real.pi) :=
    (Complex.continuous_re.comp hr).div_const _
  have he : (∫ t in a..b, (rightLogDerivative t).re) = (∫ t in a..b, rightLogDerivative t).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hr.intervalIntegrable a b)
  unfold bandBulkDensity
  rw [intervalIntegral.integral_add ((RvM.mu_continuous gammaFacts).intervalIntegrable a b)
    (hc.intervalIntegrable a b), ← smoothCount_sub, intervalIntegral.integral_div, he,
    rightLandauLine]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have hf : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [hf, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold rightLogDerivative
  ring

/-- Primitive normalized so its difference from the signed prefix equals the
inclusive horizontal argument, including at the endpoint 1. -/
def bandBulkPrimitive (t : ℝ) : ℝ :=
  primePrefix 1 1 - inclusiveHorizontalArgument 1 + ∫ s in (1:ℝ)..t, bandBulkDensity s

theorem bandBulkPrimitive_deriv (t : ℝ) : HasDerivAt bandBulkPrimitive (bandBulkDensity t) t := by
  have h := continuous_bandBulkDensity
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 1 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add _

theorem primePrefix_sub_bulk {t : ℝ} (ht : 1 ≤ t) :
    primePrefix 1 t - bandBulkPrimitive t = inclusiveHorizontalArgument t := by
  unfold bandBulkPrimitive
  rw [integral_bandBulkDensity, bandContour_prefix_eq_count, bandContour_prefix_eq_count]
  have h := discrepancy_sub_eq_horizontal_add_right (a := 1) le_rfl ht
  unfold discrepancy at h
  linarith only [h]

/-- Exact split for the actual projected sum, at every frequency. -/
theorem ordinateSum_eq_horizontal_add_bulk {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    ordinateSum T u = ordinateAbelAmplitude inclusiveHorizontalArgument T u +
      ∫ t in (1:ℝ)..T, ZeroOrdinate.phase u t * (bandBulkDensity t : ℂ) := by
  have hp : Continuous bandBulkPrimitive :=
    continuous_iff_continuousAt.mpr fun t => (bandBulkPrimitive_deriv t).continuousAt
  have hi : IntervalIntegrable (fun t => (bandBulkPrimitive t:ℂ) * ordinateWaveDerivative u t)
      volume 1 T :=
    ((Complex.continuous_ofReal.comp hp).mul
      (continuous_ordinateWaveDerivative u)).intervalIntegrable _ _
  have he : ordinateAbelAmplitude (fun t => primePrefix 1 t - bandBulkPrimitive t) T u =
      ordinateAbelAmplitude inclusiveHorizontalArgument T u := by
    apply ordinateAbelAmplitude_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact primePrefix_sub_bulk ht.1
  rw [← he, ordinateAbelAmplitude_sub (primePrefix_wave_intervalIntegrable hT u) hi,
    ordinateAbelAmplitude_of_deriv bandBulkPrimitive_deriv continuous_bandBulkDensity,
    ordinateAbelAmplitude_primePrefix hT, sub_add_cancel]

theorem ordinateSum_eq_horizontal_add_gamma_add_euler {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    ordinateSum T u = ordinateAbelAmplitude inclusiveHorizontalArgument T u +
      (∫ t in (1:ℝ)..T, ZeroOrdinate.phase u t * (mu t : ℂ)) +
      (1 / Real.pi : ℂ) *
        ∫ t in (1:ℝ)..T, ZeroOrdinate.phase u t * ((rightLogDerivative t).re:ℂ) := by
  have hp := contour_phase_continuous u
  have hg : Continuous (fun t => ZeroOrdinate.phase u t * (mu t:ℂ)) :=
    hp.mul (Complex.continuous_ofReal.comp (RvM.mu_continuous gammaFacts))
  have he : Continuous (fun t => (1 / Real.pi : ℂ) *
      (ZeroOrdinate.phase u t * ((rightLogDerivative t).re:ℂ))) :=
    continuous_const.mul (hp.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_re.comp rightLogDerivative_contDiff.continuous)))
  have h (t : ℝ) : ZeroOrdinate.phase u t * (bandBulkDensity t : ℂ) =
      ZeroOrdinate.phase u t * (mu t:ℂ) + (1 / Real.pi : ℂ) *
      (ZeroOrdinate.phase u t * ((rightLogDerivative t).re:ℂ)) := by
    unfold bandBulkDensity
    push_cast
    ring
  rw [ordinateSum_eq_horizontal_add_bulk hT]
  simp_rw [h]
  rw [intervalIntegral.integral_add (hg.intervalIntegrable 1 T) (he.intervalIntegrable 1 T),
    intervalIntegral.integral_const_mul, add_assoc]

theorem continuous_horizontalAbelAmplitude {T : ℝ} (hT : 1 ≤ T) :
    Continuous (ordinateAbelAmplitude inclusiveHorizontalArgument T) := by
  let f := fun u t : ℝ => ZeroOrdinate.phase u t * (bandBulkDensity t : ℂ)
  have hf : Continuous (Function.uncurry f) := by
    have hp : Continuous (fun x : ℝ × ℝ => ZeroOrdinate.phase x.1 x.2) := by
      unfold ZeroOrdinate.phase
      fun_prop
    exact hp.mul (Complex.continuous_ofReal.comp (continuous_bandBulkDensity.comp continuous_snd))
  have hi : Continuous (fun u : ℝ => ∫ t in (1:ℝ)..T, f u t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 1 T
  have hc : Continuous (ordinateSum T) := by
    unfold ordinateSum ActualZeroOrdinate.sum ZeroOrdinate.phase
    fun_prop
  have he : ordinateAbelAmplitude inclusiveHorizontalArgument T =
      fun u => ordinateSum T u - ∫ t in (1:ℝ)..T, f u t := by
    funext u
    dsimp only [f]
    rw [ordinateSum_eq_horizontal_add_bulk hT, add_sub_cancel_right]
  rw [he]
  exact hc.sub hi

end RiemannResearch.Analysis.MontgomeryPrimeTrace
