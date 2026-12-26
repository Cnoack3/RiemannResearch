/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GaussianFourierInversion
import RiemannResearch.Analysis.GaussianPolynomialFourier
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The full-line double-pole integral

The pole evaluation in the Mellin calculation in
`THEOREM_CATALOG_QUADRATIC_SELBERG_20261226.md` follows by Fourier inversion.
Self-convolution of a modulated exponential on the positive half-line
produces the factor Y. The proof keeps the Jacobian 2π explicit.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Convolution FourierTransform Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open GaussianPolynomialFourier

private def den (a γ t : ℝ) : ℂ := a + ((t - γ : ℝ) : ℂ) * Complex.I

private def ray (a γ : ℝ) : ℝ → ℂ :=
  (Ioi 0).indicator (fun x : ℝ => Complex.exp ((-(a : ℂ) + γ * Complex.I) * x))

private def raySquare (a γ : ℝ) : ℝ → ℂ :=
  ray a γ ⋆[ContinuousLinearMap.mul ℂ ℂ] ray a γ

private theorem ray_integrable {a : ℝ} (ha : 0 < a) (γ : ℝ) :
    Integrable (ray a γ) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
  exact integrableOn_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos ha) 0

private theorem raySquare_eq {x : ℝ} (hx : 0 < x) (a γ : ℝ) :
    raySquare a γ x = (x : ℂ) * Complex.exp ((-(a : ℂ) + γ * Complex.I) * x) := by
  let c : ℂ := -(a : ℂ) + γ * Complex.I
  have he (u : ℝ) : ray a γ u * ray a γ (x - u) =
      (Ioo 0 x).indicator (fun _ : ℝ => Complex.exp (c * x)) u := by
    by_cases hu : 0 < u
    · rw [ray, indicator_of_mem (show u ∈ Ioi 0 from hu)]
      by_cases hv : u < x
      · rw [indicator_of_mem (show x - u ∈ Ioi 0 from sub_pos.mpr hv),
          indicator_of_mem (show u ∈ Ioo 0 x from ⟨hu, hv⟩), ← Complex.exp_add]
        dsimp [c]
        push_cast
        congr 1
        ring
      · rw [indicator_of_notMem (show x - u ∉ Ioi 0 from fun h => hv (sub_pos.mp h)),
          indicator_of_notMem (show u ∉ Ioo 0 x from fun h => hv h.2), mul_zero]
    · rw [ray, indicator_of_notMem (show u ∉ Ioi 0 from hu),
        indicator_of_notMem (show u ∉ Ioo 0 x from fun h => hu h.1), zero_mul]
  rw [raySquare, convolution_def]
  change (∫ u : ℝ, ray a γ u * ray a γ (x - u)) = _
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx.le, Complex.real_smul]

private theorem ray_fourier {a : ℝ} (ha : 0 < a) (γ t : ℝ) :
    𝓕 (ray a γ) (t / (2 * Real.pi)) = (den a γ t)⁻¹ := by
  have he (x : ℝ) : Complex.exp (-Complex.I * t * x) * ray a γ x =
      (Ioi 0).indicator (fun u : ℝ => Complex.exp (-(den a γ t) * u)) x := by
    by_cases hx : x ∈ Ioi 0
    · rw [ray, indicator_of_mem hx, indicator_of_mem hx, ← Complex.exp_add]
      unfold den
      push_cast
      congr 1
      ring
    · simp [ray, hx]
  have hr : (-(den a γ t)).re < 0 := by simpa [den] using neg_neg_of_pos ha
  rw [fourier_eq_scaled_transform, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * Real.pi ≠ 0),
    transform, mul_inv_cancel_left₀ (by exact_mod_cast
      (show (2 : ℝ) * Real.pi ≠ 0 by positivity) : (2 * Real.pi : ℂ) ≠ 0)]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi hr 0]
  simp

private theorem transform_raySquare {a : ℝ} (ha : 0 < a) (γ t : ℝ) :
    transform (raySquare a γ) t = (2 * Real.pi : ℂ)⁻¹ * ((den a γ t) ^ 2)⁻¹ := by
  rw [transform_eq_fourier, raySquare, Real.fourier_mul_convolution_eq
    (ray_integrable ha γ) (ray_integrable ha γ), ray_fourier ha, ← inv_pow, sq]

private theorem pole_norm (a γ t : ℝ) :
    ‖((den a γ t) ^ 2)⁻¹‖ = (a ^ 2 + (t - γ) ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [den, sq]

private theorem pole_weight_integrable {a : ℝ} (ha : 0 < a) (γ : ℝ) :
    Integrable (fun t : ℝ => (a ^ 2 + (t - γ) ^ 2)⁻¹) := by
  have h := (integrable_comp_mul_left_iff (fun x : ℝ => (1 + x ^ 2)⁻¹)
    (inv_ne_zero ha.ne')).mpr integrable_inv_one_add_sq
  have he (x : ℝ) : (a ^ 2 + (x - γ) ^ 2)⁻¹ =
      (a ^ 2)⁻¹ * (1 + (a⁻¹ * (x - γ)) ^ 2)⁻¹ := by
    rw [← mul_inv]
    congr 1
    field_simp
  simp_rw [he]
  exact (h.comp_sub_right γ).const_mul _

private theorem den_ne {a : ℝ} (ha : 0 < a) (γ t : ℝ) : den a γ t ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  exact ha.ne' (by simpa [den] using hh)

private theorem transform_raySquare_integrable {a : ℝ} (ha : 0 < a) (γ : ℝ) :
    Integrable (transform (raySquare a γ)) := by
  simp_rw [show transform (raySquare a γ) = _ from funext (transform_raySquare ha γ)]
  apply Integrable.const_mul
  have hc : Continuous (fun t : ℝ => ((den a γ t) ^ 2)⁻¹) :=
    (show Continuous (fun t : ℝ => den a γ t ^ 2) by unfold den; fun_prop).inv₀
      (fun t => pow_ne_zero 2 (den_ne ha γ t))
  exact (pole_weight_integrable ha γ).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => (pole_norm a γ t).le)

private theorem factor_pole {a : ℝ} (ha : 0 < a) (Y γ t : ℝ) :
    Complex.exp ((a + (t : ℂ) * Complex.I) * Y) / (den a γ t) ^ 2 =
      ((2 * Real.pi : ℂ) * Complex.exp ((a : ℂ) * Y)) *
        (Complex.exp (Complex.I * Y * t) * transform (raySquare a γ) t) := by
  rw [transform_raySquare ha, div_eq_mul_inv,
    show ((a : ℂ) + t * Complex.I) * Y = (a : ℂ) * Y + Complex.I * Y * t by ring,
    Complex.exp_add]
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
  field_simp

/-- Absolute integrability holds for all real Y and all translates. -/
theorem pole_integrable {a : ℝ} (ha : 0 < a) (Y γ : ℝ) :
    Integrable (fun t : ℝ => Complex.exp ((a + (t : ℂ) * Complex.I) * Y) /
      (a + ((t - γ : ℝ) : ℂ) * Complex.I) ^ 2) := by
  change Integrable (fun t : ℝ => Complex.exp ((a + (t : ℂ) * Complex.I) * Y) /
    (den a γ t) ^ 2)
  simp_rw [factor_pole ha Y γ]
  apply Integrable.const_mul
  have hc : Continuous (fun t : ℝ => Complex.exp (Complex.I * Y * t)) := by fun_prop
  have hi := transform_raySquare_integrable ha γ
  exact hi.norm.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun t => by simp [Complex.norm_exp])

/-- Full-line inversion of the translated second-order pole. -/
theorem pole_integral {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) (γ : ℝ) :
    (∫ t : ℝ, Complex.exp ((a + (t : ℂ) * Complex.I) * Y) /
      (a + ((t - γ : ℝ) : ℂ) * Complex.I) ^ 2) =
      (2 * Real.pi : ℂ) * Y * Complex.exp ((γ : ℂ) * Complex.I * Y) := by
  have hc : ContinuousAt (raySquare a γ) Y := by
    have hf : Continuous (fun x : ℝ =>
        (x : ℂ) * Complex.exp ((-(a : ℂ) + γ * Complex.I) * x)) := by fun_prop
    exact hf.continuousAt.congr ((eventually_gt_nhds hY).mono fun x hx =>
      (raySquare_eq hx a γ).symm)
  have hi : Integrable (raySquare a γ) :=
    (ray_integrable ha γ).integrable_convolution _ (ray_integrable ha γ)
  change (∫ t : ℝ, Complex.exp ((a + (t : ℂ) * Complex.I) * Y) / (den a γ t) ^ 2) = _
  simp_rw [factor_pole ha Y γ]
  rw [integral_const_mul, inverse_integral_eq hi (transform_raySquare_integrable ha γ) hc,
    raySquare_eq hY]
  rw [mul_mul_mul_comm, ← Complex.exp_add,
    show (a : ℂ) * Y + (-(a : ℂ) + γ * Complex.I) * Y = (γ : ℂ) * Complex.I * Y by ring]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pole_integrable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pole_integrable

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pole_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pole_integral

end RiemannResearch.Analysis.QuadraticSelbergWindow
