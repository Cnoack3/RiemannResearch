/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SampledHorizontalArgument
import RiemannResearch.Analysis.SampledRightLandauFMZ
import RiemannResearch.Analysis.ActualZeroGaussianLaplace
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.Expansion
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The vertical increment as a sum of Poisson masses over actual zeros

The real part of the xi logarithmic derivative at 2 + it is a convergent sum
of positive Poisson densities. Integrating over a forward window gives an
arctangent difference for every nontrivial zero, with width 2 − Re ρ. The
outer sum samples each positive zero occurrence up to T. The inner sum uses
the full zero set with both signs of the ordinate and analytic multiplicity.
The difference between this sum and the archimedean integral is precisely
twice the signed right Landau line. Its squared-logarithm asymptotic follows
from the occurrence average in SampledRightLandauFMZ.

Source: the user's signed prime contour question, the reflected xi identity
in XiPrime.ExplicitFormula.ZeroFree, and the Poisson antiderivative in
InghamCauchyKernel. No critical-line hypothesis is used.
-/

noncomputable section

open Filter MeasureTheory Set Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap ZeroOrdinate

/-- The archimedean density from the gamma factor and the two polynomial factors of xi. -/
def rightArchDensity (t : ℝ) : ℝ := (Lfn ((2 : ℂ) + t * Complex.I)).re / Real.pi

/-- The real part of the logarithmic derivative of xi at 2 + it, in counting units. -/
def rightXiDensity (t : ℝ) : ℝ := (logDeriv xi ((2 : ℂ) + t * Complex.I)).re / Real.pi

/-- One Poisson density in the right-line reading. Its width retains the actual horizontal mark. -/
def rightPoissonDensity (ρ : zetaZeroConfig.carrier) (t : ℝ) : ℝ :=
  (zeroMult (ρ : ℂ) : ℝ) *
    ((2 - (ρ : ℂ).re) / ((2 - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2)) / Real.pi

/-- The exact mass of that Poisson density between the specified endpoints. -/
def rightPoissonAngle (ρ : zetaZeroConfig.carrier) (a b : ℝ) : ℝ :=
  (zeroMult (ρ : ℂ) : ℝ) *
    (Real.arctan ((b - (ρ : ℂ).im) / (2 - (ρ : ℂ).re)) -
      Real.arctan ((a - (ρ : ℂ).im) / (2 - (ρ : ℂ).re))) / Real.pi

private theorem rightPoisson_width_pos (ρ : zetaZeroConfig.carrier) :
    0 < 2 - (ρ : ℂ).re := by
  have hz : IsNontrivialZero (ρ : ℂ) := ρ.property
  linarith only [hz.2.2]

theorem continuous_rightArchDensity : Continuous rightArchDensity := by
  have h : Continuous (fun t : ℝ => Lfn ((2 : ℂ) + t * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (analyticAt_Lfn_of_one_lt
      (show 1 < ((2 : ℂ) + t * Complex.I).re by norm_num)).continuousAt.comp
      (f := fun t : ℝ => (2 : ℂ) + t * Complex.I) (x := t) (by fun_prop)
  exact (Complex.continuous_re.comp h).div_const _

theorem rightXiDensity_eq_arch_add_zeta (t : ℝ) :
    rightXiDensity t = rightArchDensity t + (rightLogDerivative t).re / Real.pi := by
  let s : ℂ := 2 + t * Complex.I
  have hs : 1 < s.re := by norm_num [s]
  have h1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have h := logDeriv_xi_eq (zero_lt_one.trans hs) h1 (riemannZeta_ne_zero_of_one_le_re hs.le)
  change (logDeriv xi s).re / Real.pi = (Lfn s).re / Real.pi +
    (logDeriv riemannZeta s).re / Real.pi
  rw [h, Complex.add_re, add_div]

theorem continuous_rightXiDensity : Continuous rightXiDensity := by
  rw [funext rightXiDensity_eq_arch_add_zeta]
  exact continuous_rightArchDensity.add
    ((Complex.continuous_re.comp rightLogDerivative_contDiff.continuous).div_const _)

theorem rightPoissonDensity_nonneg (ρ : zetaZeroConfig.carrier) (t : ℝ) :
    0 ≤ rightPoissonDensity ρ t := by
  have hd := rightPoisson_width_pos ρ
  unfold rightPoissonDensity
  positivity

theorem continuous_rightPoissonDensity (ρ : zetaZeroConfig.carrier) :
    Continuous (rightPoissonDensity ρ) := by
  have hd := rightPoisson_width_pos ρ
  unfold rightPoissonDensity
  fun_prop (disch := (intro x; positivity))

theorem rightPoissonDensity_hasSum (t : ℝ) :
    HasSum (fun ρ => rightPoissonDensity ρ t) (rightXiDensity t) := by
  let s : ℂ := 2 + t * Complex.I
  have hs : 1 ≤ s.re := by norm_num [s]
  have hx := xi_ne_zero_of_one_le_re hs
  have h := (summable_re_one_div hx).hasSum
  rw [← re_logDeriv_xi_eq_tsum hx] at h
  have hterm (ρ : zetaZeroConfig.carrier) :
      (zeroMult (ρ : ℂ) : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) / Real.pi =
        rightPoissonDensity ρ t := by
    simp [s, Complex.normSq_apply, rightPoissonDensity, pow_two]
  have h' := h.div_const Real.pi
  simp_rw [hterm] at h'
  exact h'

private theorem integral_rightPoisson_core (a b γ d : ℝ) (hd : 0 < d) :
    (∫ t in a..b, d / (d ^ 2 + (t - γ) ^ 2)) =
      Real.arctan ((b - γ) / d) - Real.arctan ((a - γ) / d) := by
  have hder (t : ℝ) : HasDerivAt (fun x : ℝ => Real.arctan ((x - γ) / d))
      (d / (d ^ 2 + (t - γ) ^ 2)) t := by
    have h := (Real.hasDerivAt_arctan ((t - γ) / d)).comp t
      (((hasDerivAt_id t).sub_const γ).div_const d)
    convert h using 1 <;> first | rfl | field_simp [hd.ne']
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    ((continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun t => by dsimp; positivity)).intervalIntegrable a b)

theorem integral_rightPoissonDensity_eq_angle (ρ : zetaZeroConfig.carrier) (a b : ℝ) :
    (∫ t in a..b, rightPoissonDensity ρ t) = rightPoissonAngle ρ a b := by
  unfold rightPoissonDensity rightPoissonAngle
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    integral_rightPoisson_core a b _ _ (rightPoisson_width_pos ρ)]

/-- Nonnegativity allows the entire continuous xi density to dominate its series
of summands on every finite interval. In particular, the angle sum converges. -/
theorem rightPoissonAngle_hasSum (a b : ℝ) :
    HasSum (fun ρ => rightPoissonAngle ρ a b) (∫ t in a..b, rightXiDensity t) := by
  let : Countable zetaZeroConfig.carrier := ActualZeroGaussianLaplace.actualZero_countable
  have he : (fun t => ∑' ρ, rightPoissonDensity ρ t) = rightXiDensity :=
    funext (fun t => (rightPoissonDensity_hasSum t).tsum_eq)
  have h : HasSum (fun ρ => ∫ t in a..b, rightPoissonDensity ρ t)
      (∫ t in a..b, rightXiDensity t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence rightPoissonDensity
      (fun ρ => (continuous_rightPoissonDensity ρ).aestronglyMeasurable)
    · intro ρ
      exact Eventually.of_forall fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rightPoissonDensity_nonneg ρ t)]
    · exact Eventually.of_forall fun t _ => (rightPoissonDensity_hasSum t).summable
    · rw [he]
      exact continuous_rightXiDensity.intervalIntegrable a b
    · exact Eventually.of_forall fun t _ => rightPoissonDensity_hasSum t
  simpa only [integral_rightPoissonDensity_eq_angle] using h

/-- The exact signed vertical edge expressed as the zero masses minus the archimedean integral. -/
theorem rightPoissonAngle_tsum_sub_arch (a b : ℝ) :
    (∑' ρ, rightPoissonAngle ρ a b) - (∫ t in a..b, rightArchDensity t) =
      2 * (rightLandauLine a b 0).re := by
  have hi := rightLogDerivative_contDiff.continuous.intervalIntegrable (μ := volume) a b
  have hre : (∫ t in a..b, (rightLogDerivative t).re) =
      (∫ t in a..b, rightLogDerivative t).re := Complex.reCLM.intervalIntegral_comp_comm hi
  have hrc : Continuous (fun t => (rightLogDerivative t).re / Real.pi) :=
    (Complex.continuous_re.comp rightLogDerivative_contDiff.continuous).div_const _
  rw [(rightPoissonAngle_hasSum a b).tsum_eq]
  simp_rw [rightXiDensity_eq_arch_add_zeta]
  rw [intervalIntegral.integral_add (continuous_rightArchDensity.intervalIntegrable a b)
    (hrc.intervalIntegrable a b), add_sub_cancel_left, intervalIntegral.integral_div, hre,
    rightLandauLine]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have he : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold rightLogDerivative
  ring

/-- The complete Poisson angle sum sampled at each forward window. -/
def sampledRightPoisson (T q : ℝ) : ℝ :=
  (∑ i : Copies T, ∑' ρ, rightPoissonAngle ρ (copyOrdinate T i)
    (min T (copyOrdinate T i + q / unfoldingScale T))) / unfoldedCutoff T

/-- The same windows with the archimedean density. -/
def sampledRightArch (T q : ℝ) : ℝ :=
  (∑ i : Copies T, ∫ t in (copyOrdinate T i)..(min T (copyOrdinate T i + q / unfoldingScale T)),
    rightArchDensity t) / unfoldedCutoff T

theorem sampledRightPoisson_sub_arch (T q : ℝ) :
    sampledRightPoisson T q - sampledRightArch T q = 2 * sampledRightLandauLine T q := by
  unfold sampledRightPoisson sampledRightArch sampledRightLandauLine
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [rightPoissonAngle_tsum_sub_arch]
  rw [← Finset.mul_sum, mul_div_assoc]

theorem sampledArgument_sub_horizontal_eq_poisson_sub_arch {T q : ℝ}
    (hT : 1 < T) (hq : 0 ≤ q) :
    sampledArgumentIncrement T q - sampledHorizontalArgument T q =
      sampledRightPoisson T q - sampledRightArch T q := by
  rw [sampledArgumentIncrement_eq_horizontal_add_right hT hq, sampledRightPoisson_sub_arch]
  ring

/-- Exact asymptotic of the signed difference, preserving both large terms. -/
theorem sampledRightPoisson_sub_arch_log_sq_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => Real.log T ^ 2 * (sampledRightPoisson T q - sampledRightArch T q))
      atTop (𝓝 (2 * q * ∑' n, rightLandauSquareTerm n)) := by
  have h := (sampledRightLandauLine_log_sq_tendsto q hq).const_mul 2
  rw [← mul_assoc] at h
  apply h.congr'
  filter_upwards with T
  rw [sampledRightPoisson_sub_arch]
  ring

end RiemannResearch.Analysis.MontgomeryPrimeTrace
