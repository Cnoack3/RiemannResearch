import RiemannResearch.Analysis.ReciprocalMellinEnergyLimit
import RiemannResearch.Analysis.DemodulatedPrimeRightEdge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The four signed sides of the even reciprocal Mellin reading

Functional-equation reflection makes the real residual even in frequency.
Subtracting the cosine reading of the unmarked right side before expanding
leaves a factor exp(±3u/2) − 1 in each Euler term. The other three oriented
sides and their share of the unmarked count remain explicit.
Source: the reciprocal Mellin dyadic averaging argument of December 4, 2026
and the signed contour identities in the imported project modules.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ReciprocalMellinSides

open ActualZeroOrdinate ZeroOrdinate PrimeCountingWindow LowFrequencyMellinPrimeDetector

/-- Cosine primitive normalized at height zero, including the resonant value. -/
def cosinePrimitive (t x : ℝ) : ℝ := if x = 0 then t else Real.sin (x*t) / x

theorem cosinePrimitive_neg (t x : ℝ) : cosinePrimitive t (-x) = cosinePrimitive t x := by
  by_cases h : x = 0
  · simp [h]
  · simp [cosinePrimitive, h, neg_mul, Real.sin_neg]

theorem finitePhaseKernel_re_eq (a b x : ℝ) :
    (finitePhaseKernel a b x).re = cosinePrimitive b x - cosinePrimitive a x := by
  by_cases h : x = 0
  · simp [h, finitePhaseKernel, cosinePrimitive]
  · rw [finitePhaseKernel, if_neg h, Complex.div_re]
    simp [cosinePrimitive, h, Complex.normSq_apply, Complex.exp_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.sub_re]
    field_simp

/-- The coefficient of the normalized right line after removing its exponential tilt. -/
def cosineTerm (A T u : ℝ) (n : ℕ) : ℝ :=
  mangoldtSquareCoeff n * (finitePhaseKernel A T (u - Real.log n)).re

theorem cosineTerm_hasSum (A T u : ℝ) :
    HasSum (cosineTerm A T u) (∑' n : ℕ, (mangoldtSquareCoeff n : ℂ) *
      finitePhaseKernel A T (u - Real.log n)).re := by
  have h := (summable_mangoldtKernel A T (fun n => u - Real.log n)).hasSum
  change HasSum (fun n : ℕ => mangoldtSquareCoeff n *
    (finitePhaseKernel A T (u - Real.log n)).re) _
  simpa [Complex.mul_re] using Complex.reCLM.hasSum h

theorem rightLandauLine_re_eq (A T u : ℝ) :
    (rightLandauLine A T u).re =
      -(Real.exp (3*u/2)/(2*Real.pi)) * ∑' n, cosineTerm A T u n := by
  rw [rightLandauLine_eq_kernel_tsum, (cosineTerm_hasSum A T u).tsum_eq]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero]

/-- Abel cosine reading of the complete unmarked, right-continuous count. -/
def countCosine (A T u : ℝ) : ℝ :=
  primePrefix A T + ∫ t in (0:ℝ)..T, (primePrefix A T - primePrefix A t) *
    (-u * Real.sin (u*t))

theorem countCosine_neg (A T u : ℝ) : countCosine A T (-u) = countCosine A T u := by
  simp [countCosine, neg_mul, Real.sin_neg]

/-- Cosine projection of the zero-frequency von Mangoldt right-line density. -/
def rightCountCosine (A T u : ℝ) : ℝ :=
  -((∑' n, cosineTerm A T u n) + ∑' n, cosineTerm A T (-u) n) / (4*Real.pi)

/-- Real even right side after subtracting its unmarked reading. -/
def rightDefect (A T u : ℝ) : ℝ :=
  ((rightLandauLine A T u).re + (rightLandauLine A T (-u)).re)/2 - rightCountCosine A T u

/-- Left side directed downwards, bottom and top with their original signs. -/
def threeSides (A T u : ℝ) : ℝ :=
  (horizontalLandauCorrection A T u - leftLandauLine A T u).re

/-- Remaining three signed sides with the complementary unmarked count. -/
def boundaryDefect (A T u : ℝ) : ℝ :=
  (threeSides A T u + threeSides A T (-u))/2 - (countCosine A T u - rightCountCosine A T u)

/-- The even symmetrization preserves the full real marked reading at regular heights. -/
theorem contourResidual_neg {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hb : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    contourResidual A T (-u) = contourResidual A T u := by
  rw [contourResidual_eq hA hAT hb hreg, contourResidual_eq hA hAT hb hreg]
  simp only [neg_mul, Real.cos_neg, Real.cosh_neg]

private theorem marked_eq (A T u : ℝ) :
    (primeRectangleAmplitude A T u).re = (rightLandauLine A T u).re + threeSides A T u := by
  rw [primeRectangleAmplitude, ← rightLandauLine_eq_kernel_tsum]
  simp only [threeSides, Complex.add_re, Complex.sub_re]
  ring

theorem contourResidual_eq_right_add_boundary {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hb : cutoff A = ∅) (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    contourResidual A T u = rightDefect A T u + boundaryDefect A T u := by
  have h (v : ℝ) : contourResidual A T v =
      (rightLandauLine A T v).re + threeSides A T v - countCosine A T v := by
    rw [contourResidual_eq_primePrefix_integral hA hb (hA.le.trans hAT), marked_eq]
    rfl
  have hp := h u
  have hm := h (-u)
  rw [contourResidual_neg hA hAT hb hreg, countCosine_neg] at hm
  unfold rightDefect boundaryDefect
  linarith only [hp,hm]

/-- The two frequency signs keep both endpoints of each actual Euler term. -/
def evenEulerTerm (A T u : ℝ) (n : ℕ) : ℝ :=
  (Real.exp (3*u/2)-1) * cosineTerm A T u n +
  (Real.exp (3*(-u)/2)-1) * cosineTerm A T (-u) n

theorem evenEulerTerm_summable (A T u : ℝ) : Summable (evenEulerTerm A T u) :=
  ((cosineTerm_hasSum A T u).summable.mul_left _).add
    ((cosineTerm_hasSum A T (-u)).summable.mul_left _)

theorem rightDefect_eq_euler (A T u : ℝ) :
    rightDefect A T u = -(∑' n, evenEulerTerm A T u n)/(4*Real.pi) := by
  unfold rightDefect rightCountCosine evenEulerTerm
  rw [rightLandauLine_re_eq, rightLandauLine_re_eq,
    (((cosineTerm_hasSum A T u).summable.mul_left _).tsum_add
      ((cosineTerm_hasSum A T (-u)).summable.mul_left _)), tsum_mul_left, tsum_mul_left]
  field_simp
  ring

#print axioms contourResidual_eq_right_add_boundary
#print axioms rightDefect_eq_euler
end RiemannResearch.Analysis.ReciprocalMellinSides
