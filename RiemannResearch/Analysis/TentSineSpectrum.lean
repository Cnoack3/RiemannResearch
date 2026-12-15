import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # The sine covariance on the Fourier side

The tent inversion convention includes 2π in the Fourier character.
We evaluate the complete signed model integral, including zero frequency,
by interchanging the transforms of the test tent and the unit tent.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped FourierTransform
namespace RiemannResearch.Analysis.TentSpectralPairing
open TentFourierInversion TentFourierIntegral MarkedFourierTail
open DyadicGapVarianceDuality (sineTriangle sineTriangle_eq_weighted)

def formFactor (ξ : ℝ) := min |ξ| 1

theorem transform_integrable (r : ℝ) : Integrable (tentTransform r) :=
  (tentTransform_integrable_complex r).re

theorem transform_sinc (r ξ : ℝ) :
    tentTransform r ξ = r^2 * Real.sinc (Real.pi*r*ξ)^2 := by
  by_cases hz : ξ = 0
  · simp [hz,tentTransform]
  by_cases hr : r = 0
  · simp [hr,tentTransform]
  rw [tentTransform,if_neg hz,
    Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hr) hz)]
  field_simp

theorem integral_transform {r : ℝ} (hr : 0 ≤ r) :
    (∫ ξ, tentTransform r ξ) = r := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa [tent,max_eq_left hr] using integral_tentTransform_phase r hr 0

theorem integral_tent_mass (r : ℝ) (hr : 0 ≤ r) : (∫ u, tent r u) = r^2 := by
  apply Complex.ofReal_injective
  have h := fourier_tent_eq_tentTransform r hr 0
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  simpa [tentTransform,integral_complex_ofReal] using h

private def kernel (x ξ : ℝ) := Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)

private theorem dual_tent {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (∫ ξ : ℝ, tentTransform r ξ * tent b ξ) = ∫ u, tent r u * tentTransform b u := by
  let F := fun ξ u => kernel u ξ * ((tent r u:ℂ)*(tent b ξ:ℂ))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hb' : Integrable (fun ξ => (tent b ξ:ℂ)) := (tent_integrable b).ofReal
    have hr' : Integrable (fun u => (tent r u:ℂ)) := (tent_integrable r).ofReal
    have h := (hb'.mul_prod hr').norm
    have hc : Continuous (Function.uncurry F) := by
      unfold F Function.uncurry kernel tent
      fun_prop
    apply h.mono' hc.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    simp only [Function.uncurry,F,kernel,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact le_of_eq (mul_comm _ _)
  have hft (a : ℝ) (ha : 0 ≤ a) (y : ℝ) :
      (tentTransform a y : ℂ) = ∫ x : ℝ, kernel x y * (tent a x:ℂ) := by
    rw [← fourier_tent_eq_tentTransform a ha, Real.fourier_real_eq_integral_exp_smul]
    simp only [kernel,smul_eq_mul]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  calc
    _ = ∫ ξ : ℝ, ∫ u : ℝ, F ξ u := by
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      rw [Complex.ofReal_mul,hft r hr,← integral_mul_const]
      simp only [F,mul_assoc]
    _ = ∫ u : ℝ, ∫ ξ : ℝ, F ξ u := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      rw [Complex.ofReal_mul,hft b hb,← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      have he : kernel u ξ = kernel ξ u := by
        unfold kernel; rw [mul_right_comm (-2*Real.pi)]
      dsimp only [F]
      rw [he]; ring

theorem model_integrable (r : ℝ) :
    Integrable (fun ξ => tentTransform r ξ * formFactor ξ) := by
  have h := transform_integrable r
  have hc : Continuous formFactor := by unfold formFactor; fun_prop
  apply h.norm.mono' (h.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  refine ae_of_all _ fun ξ => ?_
  change ‖tentTransform r ξ * formFactor ξ‖ ≤ ‖tentTransform r ξ‖
  rw [norm_mul,Real.norm_eq_abs (formFactor ξ),abs_of_nonneg (show 0 ≤ formFactor ξ from
    le_min (abs_nonneg _) zero_le_one)]
  exact mul_le_of_le_one_right (norm_nonneg _) (min_le_right _ _)

private theorem model_complement (r : ℝ) (hr : 0 ≤ r) :
    (∫ u, tent r u * tentTransform 1 u) = r^2 - sineTriangle r := by
  let F := fun u => tent r u * Real.sinc (Real.pi*u)^2
  have hf : Continuous F := by unfold F tent; fun_prop
  have he (x : ℝ) : F (-x) = F x := by simp [F,tent]
  have hs : Function.support F ⊆ Ioc (-r) r := by
    intro u h
    apply tent_support_subset r
    change tent r u ≠ 0
    change F u ≠ 0 at h
    exact fun hu => h (by simp [F,hu])
  have hneg := intervalIntegral.integral_comp_neg (a:=0) (b:=r) F
  simp only [he,neg_zero] at hneg
  have hpos : (∫ u in (0:ℝ)..r, F u) =
      ∫ u in (0:ℝ)..r, (r-u) * Real.sinc (Real.pi*u)^2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hr] at hu
    simp [F,tent,abs_of_nonneg hu.1,max_eq_left (sub_nonneg.mpr hu.2)]
  have htr := sineTriangle_eq_weighted r
  have hlin : Continuous (fun u => r-u) := by fun_prop
  have hsq : Continuous (fun u => (r-u) * Real.sinc (Real.pi*u)^2) := by fun_prop
  simp only [mul_sub,mul_one] at htr
  rw [intervalIntegral.integral_sub (hlin.intervalIntegrable 0 r) (hsq.intervalIntegrable 0 r),
    intervalIntegral.integral_sub (f:=fun _ => r) (g:=fun u:ℝ => u) intervalIntegrable_const
      ((show Continuous (fun u:ℝ => u) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,integral_id] at htr
  simp only [transform_sinc,one_pow,one_mul,mul_one]
  change (∫ u, F u) = _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-r) 0)
      (hf.intervalIntegrable 0 r),← hneg,hpos]
  linarith only [htr]

theorem model_integral {r : ℝ} (hr : 0 ≤ r) :
    (∫ ξ, tentTransform r ξ * formFactor ξ) = r + sineTriangle r - r^2 := by
  have he (ξ : ℝ) : tentTransform r ξ * tent 1 ξ =
      tentTransform r ξ - tentTransform r ξ * formFactor ξ := by
    unfold tent formFactor
    rcases le_total |ξ| 1 with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h)]
      ring
  have ht := (dual_tent hr zero_le_one).trans (model_complement r hr)
  simp_rw [he] at ht
  rw [integral_sub (transform_integrable r) (model_integrable r),integral_transform hr] at ht
  linarith

end RiemannResearch.Analysis.TentSpectralPairing
