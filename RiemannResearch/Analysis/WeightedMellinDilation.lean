import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dilations and Mellin–Plancherel for complex weighted functions

We realize the space on the full positive half-line, with density
`dx/x²`, in the coordinate `u = -log x`. A representative has profile
`exp (u/2) • f (exp (-u))`. Its critical-line Mellin transform is the
Fourier transform of this profile. The real Fourier frequency is
`-Im(s)/(2π)`. Source: the user's imprimitive Euler-factor argument and
Mathlib's Mellin inversion and Fourier isometry.
-/

noncomputable section
open MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff
namespace RiemannResearch.WeightedMellin

abbrev H := Lp (α := ℝ) ℂ 2 volume
abbrev Op := H →L[ℂ] H

def profile (f : ℝ → ℂ) (u : ℝ) : ℂ := Real.exp (u/2) • f (Real.exp (-u))

def fromProfile (g : ℝ → ℂ) (x : ℝ) : ℂ := Real.exp (Real.log x/2) • g (-Real.log x)

theorem profile_fromProfile (g : ℝ → ℂ) : profile (fromProfile g) = g := by
  funext u
  simp only [profile, fromProfile, Real.log_exp, neg_neg, smul_smul, ← Real.exp_add]
  rw [show u/2 + -u/2 = 0 by ring, Real.exp_zero, one_smul]

theorem fromProfile_profile (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x) : fromProfile (profile f) x = f x := by
  simp only [fromProfile, profile, neg_neg, Real.exp_log hx, smul_smul, ← Real.exp_add]
  rw [show Real.log x/2 + -Real.log x/2 = 0 by ring, Real.exp_zero, one_smul]

private theorem coord_image : (Real.exp ∘ Neg.neg) '' (univ : Set ℝ) = Ioi 0 := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

private theorem coord_inj : (univ : Set ℝ).InjOn (Real.exp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)

private theorem coord_deriv (u : ℝ) (_ : u ∈ (univ : Set ℝ)) :
    HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-u)) univ u :=
  mul_neg_one (Real.exp (-u)) ▸
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).hasDerivWithinAt

private theorem coord_energy (f : ℝ → ℂ) (u : ℝ) :
    |-(Real.exp (-u))| • (‖f (Real.exp (-u))‖ ^ 2 / Real.exp (-u) ^ 2) =
      ‖profile f u‖ ^ 2 := by
  rw [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul, profile, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have he : Real.exp (u/2)^2 = Real.exp u := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [he, Real.exp_neg]
  field_simp [Real.exp_ne_zero]

theorem weighted_energy (f : ℝ → ℂ) :
    (∫ u : ℝ, ‖profile f u‖ ^ 2) = ∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2/x^2 := by
  rw [← coord_image, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    coord_deriv coord_inj]
  simp only [Measure.restrict_univ, Function.comp_apply, coord_energy]

theorem profile_memLp_iff (f : ℝ → ℂ) (hf : Measurable f) :
    MemLp (profile f) 2 volume ↔ IntegrableOn (fun x : ℝ => ‖f x‖ ^ 2/x^2) (Ioi 0) := by
  have hm : Measurable (profile f) := by unfold profile; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, ← coord_image,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ coord_deriv coord_inj]
  simp only [integrableOn_univ, Function.comp_apply, coord_energy]

private theorem norm_sq_L2 (g : H) : ‖g‖ ^ 2 = ∫ u : ℝ, ‖g u‖ ^ 2 := by
  calc
    ‖g‖ ^ 2 = RCLike.re (inner ℂ g g) := norm_sq_eq_re_inner (𝕜 := ℂ) g
    _ = RCLike.re (∫ u : ℝ, inner ℂ (g u) (g u)) := congrArg RCLike.re (L2.inner_def g g)
    _ = ∫ u : ℝ, RCLike.re (inner ℂ (g u) (g u)) := (integral_re (L2.integrable_inner g g)).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall
      fun u => (norm_sq_eq_re_inner (𝕜 := ℂ) (g u)).symm)

/-- Complex Mellin–Plancherel in ordinary Fourier frequency. -/
theorem mellin_plancherel (f : ℝ → ℂ) (hf : MemLp (profile f) 2 volume) :
    ‖Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp _)‖ ^ 2 = ∫ x in Ioi (0:ℝ), ‖f x‖ ^ 2/x^2 := by
  rw [LinearIsometryEquiv.norm_map, norm_sq_L2, ← weighted_energy]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)

/-- The classical integral has the same frequency and sign conventions as the
Fourier isometry. Pointwise use of the integral requires convergence. -/
theorem mellin_critical (f : ℝ → ℂ) (t : ℝ) :
    mellin f (-(1/2 + (t:ℂ)*Complex.I)) = 𝓕 (profile f) (-t/(2*Real.pi)) := by
  rw [mellin_eq_fourier]
  have hre : (-(1/2+(t:ℂ)*Complex.I):ℂ).re = -(1/2:ℝ) := by simp
  have him : (-(1/2+(t:ℂ)*Complex.I):ℂ).im = -t := by simp
  simp only [hre, him, neg_neg]
  have hh : (fun u : ℝ => Real.exp (1/2*u) • f (Real.exp (-u))) = profile f := by
    funext u
    rw [profile, show 1/2*u = u/2 by ring]
  rw [hh]

/-- On L¹ ∩ L² the integral Fourier transform represents the Hilbert-space
transform. Test against compactly supported smooth functions to compare them. -/
theorem fourier_L2_agrees (f : ℝ → ℂ) (h1 : Integrable f) (h2 : MemLp f 2 volume) :
    ((𝓕 (h2.toLp f) : H) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  let g : H := h2.toLp f
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h1
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro φ hφ hcompact
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hcompact.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let v : SchwartzMap ℝ ℂ := hcomp.toSchwartzMap hdiff
  have hd := congrArg (fun T : TemperedDistribution ℝ ℂ => T v)
    (Lp.fourier_toTemperedDistribution_eq g).symm
  change ∫ x, v x * (𝓕 g) x = ∫ x, v x * (𝓕 f) x
  calc
    _ = ∫ x, (𝓕 v) x * g x := by
      simpa only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
        using hd
    _ = ∫ x, (𝓕 v) x * f x := integral_congr_ae (h2.coeFn_toLp.mono
      fun x hx => congrArg (fun z : ℂ => (𝓕 v) x * z) hx)
    _ = _ := by
      simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar
        continuous_inner v.integrable h1

theorem profile_integrable_of_mellin (f : ℝ → ℂ)
    (h : MellinConvergent f (-(1/2:ℂ))) : Integrable (profile f) := by
  rw [MellinConvergent, ← coord_image, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ coord_deriv coord_inj, integrableOn_univ] at h
  convert h using 1
  funext u
  change profile f u = |-(Real.exp (-u))| •
    (((Real.exp (-u):ℝ):ℂ) ^ (-(1/2:ℂ)-1) • f (Real.exp (-u)))
  have he : (Real.exp (-u):ℂ) ^ (-(1/2:ℂ)-1) =
      Complex.ofReal (Real.exp (-u) ^ (-(3/2) : ℝ)) := by
    calc
      _ = (Real.exp (-u):ℂ) ^ Complex.ofReal (-(3/2):ℝ) := by congr 1; norm_num
      _ = _ := (Complex.ofReal_cpow (Real.exp_pos _).le _).symm
  rw [he, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    abs_neg, abs_of_pos (Real.exp_pos _)]
  change Real.exp (u/2) • f (Real.exp (-u)) =
    Real.exp (-u) • Real.exp (-u * -(3/2)) • f (Real.exp (-u))
  rw [smul_smul, ← Real.exp_add, show -u + -u * -(3/2) = u/2 by ring]

/-- Parseval for the classical critical-line Mellin integral in Fourier-frequency units. -/
theorem classical_mellin_plancherel (f : ℝ → ℂ) (hf : MemLp (profile f) 2 volume)
    (h1 : MellinConvergent f (-(1/2:ℂ))) :
    (∫ ξ : ℝ, ‖mellin f (-(1/2 + ((-2*Real.pi*ξ:ℝ):ℂ)*Complex.I))‖^2) =
      ∫ x in Ioi (0:ℝ), ‖f x‖^2/x^2 := by
  rw [← mellin_plancherel f hf, norm_sq_L2]
  have h := fourier_L2_agrees _ (profile_integrable_of_mellin f h1) hf
  apply integral_congr_ae
  filter_upwards [h] with ξ hξ
  change ‖mellin f _‖ ^ 2 = ‖(𝓕 (hf.toLp _) : H) ξ‖ ^ 2
  rw [hξ, mellin_critical]
  have hfreq : -(-2*Real.pi*ξ)/(2*Real.pi) = ξ := by field_simp [Real.pi_ne_zero]
  rw [hfreq]

def weight (a : ℝ) : ℝ := Real.exp (-Real.log a / 2)

theorem weight_eq_rpow {a : ℝ} (ha : 0 < a) : weight a = a ^ (-(1/2):ℝ) := by
  rw [weight, Real.rpow_def_of_pos ha]; congr 1; ring

theorem profile_dilation (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    profile (fun x => f (x/a)) u = (weight a : ℝ) • profile f (u+Real.log a) := by
  have he : Real.exp (-(u+Real.log a)) = Real.exp (-u)/a := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log a), Real.exp_log ha, div_eq_mul_inv]
  simp only [profile, he, weight, smul_smul, ← Real.exp_add]
  congr 2
  ring

def shift (b : ℝ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (· + b) (measurePreserving_add_right volume b)

def dilation (a : ℝ) : Op := (weight a : ℂ) • (shift (Real.log a)).toContinuousLinearMap

theorem dilation_apply_ae (a : ℝ) (g : H) :
    (dilation a g : ℝ → ℂ) =ᵐ[volume] fun u => (weight a : ℂ) * g (u + Real.log a) := by
  change ((weight a : ℂ) • Lp.compMeasurePreserving _ _ g : H) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (weight a : ℂ) (Lp.compMeasurePreserving _ _ g),
    Lp.coeFn_compMeasurePreserving g (measurePreserving_add_right volume (Real.log a))] with u hu hv
  rw [hu]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hv]; rfl

private theorem nontrivial_H : Nontrivial H := by
  let v : H := indicatorConstLp 2 (s := Ioc (0:ℝ) 1) measurableSet_Ioc
    (by simp [Real.volume_Ioc]) (1:ℂ)
  have h : ‖v‖ = 1 := by
    simp [v, norm_indicatorConstLp, Measure.real, Real.volume_Ioc]
  exact ⟨⟨v,0,fun hv => by simp [hv] at h⟩⟩

theorem dilation_norm (a : ℝ) : ‖dilation a‖ = weight a := by
  let := nontrivial_H
  rw [dilation, norm_smul, LinearIsometry.norm_toContinuousLinearMap, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ weight a from (Real.exp_pos _).le)]

theorem dilation_apply_norm (a : ℝ) (g : H) : ‖dilation a g‖ = weight a * ‖g‖ := by
  change ‖(weight a:ℂ) • shift (Real.log a) g‖ = _
  rw [norm_smul, LinearIsometry.norm_map, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ weight a from (Real.exp_pos _).le)]

private theorem shift_add (a b : ℝ) (g : H) : shift a (shift b g) = shift (a+b) g := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ g) =
    Lp.compMeasurePreserving _ _ g
  rw [← Lp.compMeasurePreserving_comp_apply g (measurePreserving_add_right volume b)
    (measurePreserving_add_right volume a)]
  have h : ((fun x : ℝ => x+b) ∘ fun x => x+a) = fun x => x+(a+b) := by
    funext x; simp [Function.comp_def, add_assoc]
  congr! 2

theorem dilation_commute (a b : ℝ) : Commute (dilation a) (dilation b) := by
  apply ContinuousLinearMap.ext
  intro g
  change (weight a:ℂ) • shift (Real.log a) ((weight b:ℂ) • shift (Real.log b) g) =
    (weight b:ℂ) • shift (Real.log b) ((weight a:ℂ) • shift (Real.log a) g)
  rw [map_smul, map_smul, shift_add, shift_add, smul_smul, smul_smul, mul_comm,
    add_comm (Real.log a)]

theorem dilation_mellin (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (s : ℂ) :
    mellin (fun x => f (x/a)) (-s) = (a:ℂ)^(-s) * mellin f (-s) := by
  simpa only [div_eq_mul_inv, mul_comm _ a⁻¹, neg_neg, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg ha.le, Complex.cpow_neg, smul_eq_mul]
    using mellin_comp_mul_left f (-s) (inv_pos.mpr ha)

end RiemannResearch.WeightedMellin
