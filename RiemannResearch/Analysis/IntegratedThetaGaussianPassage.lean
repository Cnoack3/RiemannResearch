import RiemannResearch.Analysis.IntegratedThetaHeatTrace
import RiemannResearch.Analysis.ActualZeroGaussianLaplace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Gaussian convolution of the integrated-Chebyshev zero spectrum

The laws below use mean t and variance 2bt. Their complex moment-generating
functions give the exact Gaussian convolution for the actual, absolutely
convergent zero sum. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal
namespace RiemannResearch.Analysis.IntegratedThetaHeatTrace

def center (ρ : ActualZero) : ℂ := (ρ : ℂ) - ((1/2 : ℝ) : ℂ)
def coefficient (ρ : ActualZero) : ℂ :=
  (mult ρ : ℂ) * (-(((ρ : ℂ) * ((ρ : ℂ) + 1))⁻¹))
def mode (ρ : ActualZero) (u : ℝ) : ℂ :=
  coefficient ρ * Complex.exp (center ρ * (u : ℂ))

theorem center_re (ρ : ActualZero) : (center ρ).re = displacement ρ := by
  simp [center, displacement]

theorem displacement_abs_le (ρ : ActualZero) : |displacement ρ| ≤ 1/2 := by
  apply abs_le.mpr
  unfold displacement
  constructor <;> linarith [ρ.property.2.1, ρ.property.2.2]

theorem coefficient_norm_le (ρ : ActualZero) : ‖coefficient ρ‖ ≤ 2 * coeffRe ρ := by
  have hp : (coefficient ρ).re = coeffRe ρ ∧ (coefficient ρ).im = coeffIm ρ :=
    coefficient_parts ρ
  have h := Complex.norm_le_abs_re_add_abs_im (coefficient ρ)
  rw [hp.1, hp.2, abs_of_pos (coeffRe_pos ρ)] at h
  linarith [coeffIm_abs_le ρ, coeffRe_pos ρ]

theorem mode_re (ρ : ActualZero) (u : ℝ) : (mode ρ u).re = term 0 u ρ := by
  have h := term_eq_complex_re 0 u ρ
  simpa [mode, coefficient, center, mul_comm] using h.symm

theorem normal_exp_moment (μ : ℝ) (v : ℝ≥0) (s : ℝ) :
    (∫ x : ℝ, Real.exp (s*x) ∂gaussianReal μ v) = Real.exp (μ*s + (v : ℝ) * s^2/2) :=
  congrFun (mgf_id_gaussianReal (μ:=μ) (v:=v)) s

theorem mode_integrable (μ : ℝ) (v : ℝ≥0) (ρ : ActualZero) :
    Integrable (mode ρ) (gaussianReal μ v) := by
  have he : Integrable (fun u : ℝ => Complex.exp (center ρ * (u : ℂ))) (gaussianReal μ v) := by
    refine (integrable_exp_mul_gaussianReal (μ:=μ) (v:=v) (center ρ).re).mono'
      (by fun_prop) (Eventually.of_forall fun u => ?_)
    simp [Complex.norm_exp, Complex.mul_re]
  exact he.const_mul _

theorem integral_mode (μ : ℝ) (v : ℝ≥0) (ρ : ActualZero) :
    (∫ u : ℝ, mode ρ u ∂gaussianReal μ v) =
      coefficient ρ * Complex.exp (center ρ*(μ:ℂ) + ((v:ℝ):ℂ)*center ρ^2/2) := by
  unfold mode
  rw [integral_const_mul]
  exact congrArg (coefficient ρ * ·) (complexMGF_id_gaussianReal (μ:=μ) (v:=v) (center ρ))

theorem integral_mode_norm (μ : ℝ) (v : ℝ≥0) (ρ : ActualZero) :
    (∫ u : ℝ, ‖mode ρ u‖ ∂gaussianReal μ v) =
      ‖coefficient ρ‖ * Real.exp (μ*displacement ρ + (v:ℝ)*displacement ρ^2/2) := by
  simp only [mode, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, center_re, integral_const_mul, normal_exp_moment]

theorem normal_exp_bound (μ : ℝ) (v : ℝ≥0) (ρ : ActualZero) :
    Real.exp (μ*displacement ρ + (v:ℝ)*displacement ρ^2/2) ≤
      Real.exp (|μ|/2+(v:ℝ)/8) := by
  have hd := displacement_abs_le ρ
  have hd₂ := mul_self_le_mul_self (abs_nonneg _) hd
  have h1 := le_abs_self (μ*displacement ρ)
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hd (abs_nonneg μ)
  have hs : displacement ρ ^ 2 ≤ 1/4 := by nlinarith [sq_abs (displacement ρ)]
  have hv : (v : ℝ)*displacement ρ^2 ≤ (v : ℝ)*(1/4 : ℝ) :=
    mul_le_mul_of_nonneg_left hs (show 0 ≤ (v : ℝ) from v.property)
  have hm : μ * displacement ρ ≤ |μ|/2 := (h1.trans h2).trans_eq (by ring)
  have hv' : (v:ℝ)*displacement ρ^2/2 ≤ (v:ℝ)/8 := calc
    _ ≤ ((v:ℝ)*(1/4 : ℝ))/2 :=
      div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 2)
    _ = _ := by ring
  exact Real.exp_le_exp.mpr (add_le_add hm hv')

theorem term_zero_integrable (μ : ℝ) (v : ℝ≥0) (ρ : ActualZero) :
    Integrable (fun u => term 0 u ρ) (gaussianReal μ v) := by
  simpa only [RCLike.re_eq_complex_re, mode_re] using (mode_integrable μ v ρ).re

theorem term_zero_norm_integral_summable (μ : ℝ) (v : ℝ≥0) :
    Summable (fun ρ : ActualZero => ∫ u : ℝ, ‖term 0 u ρ‖ ∂gaussianReal μ v) := by
  apply Summable.of_nonneg_of_le (fun ρ => integral_nonneg fun u => norm_nonneg _)
    (f := fun ρ : ActualZero => (2 * Real.exp (|μ|/2+(v:ℝ)/8)) * coeffRe ρ)
  · intro ρ
    have h1 : (∫ u : ℝ, ‖term 0 u ρ‖ ∂gaussianReal μ v) ≤
        ∫ u : ℝ, ‖mode ρ u‖ ∂gaussianReal μ v := by
      apply integral_mono (term_zero_integrable μ v ρ).norm (mode_integrable μ v ρ).norm
      intro u
      change ‖term 0 u ρ‖ ≤ ‖mode ρ u‖
      rw [← mode_re, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    rw [integral_mode_norm] at h1
    have h2 := mul_le_mul (coefficient_norm_le ρ) (normal_exp_bound μ v ρ)
      (Real.exp_pos _).le (by have hp := coeffRe_pos ρ; positivity)
    linarith
  · exact coeffRe_summable.mul_left _

def heatVariance (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) : ℝ≥0 :=
  ⟨2*b*t, by positivity⟩

theorem integral_term_zero (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (ρ : ActualZero) :
    (∫ u : ℝ, term 0 u ρ ∂gaussianReal t (heatVariance b t hb ht)) = term b t ρ := by
  let v := heatVariance b t hb ht
  change (∫ u : ℝ, term 0 u ρ ∂gaussianReal t v) = term b t ρ
  simp_rw [← mode_re]
  have hr := integral_re (mode_integrable t v ρ)
  simp only [RCLike.re_eq_complex_re] at hr
  rw [hr, integral_mode]
  have he : center ρ*(t:ℂ) + ((v:ℝ):ℂ)*center ρ^2/2 =
      (t:ℂ) * (center ρ + (b:ℂ)*center ρ^2) := by
    change center ρ*(t:ℂ)+((2*b*t : ℝ):ℂ)*center ρ^2/2 = _
    push_cast; ring
  rw [he]
  exact (term_eq_complex_re b t ρ).symm

/-- The normalized Gaussian convolution is exactly the all-height heat trace. -/
theorem gaussian_convolution_eq_trace (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (∫ u : ℝ, trace 0 u ∂gaussianReal t (heatVariance b t hb ht)) = trace b t := by
  let v := heatVariance b t hb ht
  have h := integral_tsum_of_summable_integral_norm (term_zero_integrable t v)
    (term_zero_norm_integral_summable t v)
  change (∫ u : ℝ, ∑' ρ : ActualZero, term 0 u ρ ∂gaussianReal t v) =
    ∑' ρ : ActualZero, term b t ρ
  rw [← h]
  exact tsum_congr fun ρ => integral_term_zero b t hb ht ρ

/-- Exponential envelope on the full line, including negative Gaussian tails. -/
theorem abs_trace_zero_le (u : ℝ) :
    |trace 0 u| ≤ (∑' ρ : ActualZero, coeffRe ρ) * (2 * Real.exp (|u|/2)) := by
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded (coeffRe_summable.hasSum.mul_right (2 * Real.exp (|u|/2)))
  intro ρ
  have h1 := le_abs_self (displacement ρ*u)
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (displacement_abs_le ρ) (abs_nonneg u)
  have he : Real.exp (rate 0 ρ*u) ≤ Real.exp (|u|/2) := by
    apply Real.exp_le_exp.mpr
    simp only [rate, zero_mul, add_zero]
    linarith
  have h := mul_le_mul (phase_abs_le ρ (freq 0 ρ * u)) he (Real.exp_pos _).le
    (by have h' := coeffRe_pos ρ; positivity)
  rw [Real.norm_eq_abs, term, abs_mul, abs_of_pos (Real.exp_pos _)]
  linarith

#print axioms gaussian_convolution_eq_trace
end RiemannResearch.Analysis.IntegratedThetaHeatTrace
