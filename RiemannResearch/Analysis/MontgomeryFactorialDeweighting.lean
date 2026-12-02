import RiemannResearch.Analysis.MontgomeryCauchyGram
import RiemannResearch.Analysis.MontgomeryReconstructedGapTests
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount

/-!
# Removing Montgomery's physical Cauchy weight

For smooth tests with Fourier support in the Montgomery range, multiplication
by the squared unfolded displacement preserves the Fourier support. This
module checks the exact removal of the physical Cauchy weight and the limit
deduction given the two weighted test limits. Montgomery's analytic
form-factor theorem supplies the band-limited input on paper under RH.
-/

noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped BigOperators Topology
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.Analysis.MontgomeryPoisson

namespace RiemannResearch.Analysis.MontgomeryPositiveGap

/-- Exact removal of Montgomery's Cauchy weight at a physical pair gap δ. -/
theorem unweight_cauchy_gap (f : ℝ → ℝ) {L : ℝ} (hL : L ≠ 0) (δ : ℝ) :
    f (L * δ) = cauchyWeight δ *
      (f (L * δ) + (L * δ)^2 * f (L * δ) / (4 * L^2)) := by
  unfold cauchyWeight
  have h : 4 + δ^2 ≠ 0 := by positivity
  field_simp [h, hL]

/-- Cauchy-weighted test of the actual distinct-label pair measure. Tied labels
occur at x=0, where the arithmetic weight is one. -/
def weightedFactorialGapTest (T L : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x, cauchyWeight (x / L) * f x ∂(factorialGapMeasure T L)

theorem factorial_gap_test_eq_weighted (T : ℝ) {L : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ) :
    (∫ x, f x ∂(factorialGapMeasure T L)) =
      weightedFactorialGapTest T L f +
      (4 * L^2)⁻¹ * weightedFactorialGapTest T L (fun x => x^2 * f x) := by
  let g := fun x : ℝ => cauchyWeight (x / L) * f x
  let k := fun x : ℝ => cauchyWeight (x / L) * (x^2 * f x)
  have he (x : ℝ) : f x = g x + (4 * L^2)⁻¹ * k x := by
    have e := unweight_cauchy_gap f hL (x / L)
    rw [show L * (x / L) = x by field_simp] at e
    dsimp only [g, k]
    calc
      _ = _ := e
      _ = _ := by ring
  calc
    _ = ∫ x, (g x + (4 * L^2)⁻¹ * k x) ∂(factorialGapMeasure T L) :=
      integral_congr_ae (ae_of_all _ he)
    _ = _ := by
      rw [integral_add (integral_factorialGapMeasure T L g).1
        ((integral_factorialGapMeasure T L k).1.const_mul _), integral_const_mul]
      rfl

theorem unweighted_factorial_gap_test_tendsto {f : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun T : ℝ => weightedFactorialGapTest T (unfoldingScale T) f)
      atTop (𝓝 a))
    (hxf : Tendsto (fun T : ℝ => weightedFactorialGapTest T (unfoldingScale T)
      (fun x => x^2 * f x)) atTop (𝓝 b)) :
    Tendsto (fun T : ℝ => ∫ x, f x ∂(factorialGapMeasure T (unfoldingScale T)))
      atTop (𝓝 a) := by
  have hi : Tendsto (fun T : ℝ => (unfoldingScale T)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (2 * Real.pi)
    simpa [Function.comp_def, unfoldingScale, div_eq_mul_inv, mul_inv_rev, mul_comm] using h
  have hc : Tendsto (fun T : ℝ => (4 * (unfoldingScale T)^2)⁻¹) atTop (𝓝 0) := by
    simpa [mul_inv_rev, mul_comm, inv_pow] using (hi.pow 2).const_mul ((4 : ℝ)⁻¹)
  have h := hf.add (hc.mul hxf)
  apply (show Tendsto _ atTop (𝓝 a) by simpa only [zero_mul, add_zero] using h).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  exact (factorial_gap_test_eq_weighted T (div_pos (Real.log_pos ht) (by positivity)).ne' f).symm

#print axioms unweighted_factorial_gap_test_tendsto

end RiemannResearch.Analysis.MontgomeryPositiveGap
