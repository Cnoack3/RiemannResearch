/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandContour
import RiemannResearch.Analysis.MontgomeryPrimeProbeLogSpectrum
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount

/-! # The flat reference density in a band of the projected zero spectrum

The unfolded interval has length D = T log T / (2π). A constant unfolding
density on the physical interval [0,T] gives the Fourier amplitude
D times the continuum prime probe at Dα. Its normalized squared modulus
concentrates at zero. On every fixed band of positive radius the filtered
mass of this background tends to the value 4r² of the filter at zero.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap PositiveGapFourierTruncation
open MarkedFourierTail TentFourierInversion ZeroOrdinate

def flatBandMass (T : ℝ) : ℝ := T * Real.log T / (2 * Real.pi)

theorem flatBandMass_pos {T : ℝ} (hT : 1 < T) : 0 < flatBandMass T :=
  div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)

theorem flatBandMass_atTop : Tendsto flatBandMass atTop atTop :=
  (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const (by positivity)

def flatBandAmplitude (T α : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T, phase (α * Real.log T) t * (unfoldingScale T : ℂ)

theorem flatBandAmplitude_eq_integral {T : ℝ} (_hT : 1 < T) (α : ℝ) :
    flatBandAmplitude T α =
      ∫ t in (0 : ℝ)..T, phase (α * Real.log T) t * (unfoldingScale T : ℂ) := rfl

theorem continuous_flatBandAmplitude (T : ℝ) : Continuous (flatBandAmplitude T) := by
  unfold flatBandAmplitude
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold phase
  fun_prop

theorem flatBandAmplitude_eq_continuum {T : ℝ} (hT : 1 < T) (α : ℝ) :
    flatBandAmplitude T α = (flatBandMass T : ℂ) * primeContinuumProbe (flatBandMass T * α) := by
  have hc : (∫ t in (0 : ℝ)..T, phase (α * Real.log T) t) = logBoxProbe T (α * Real.log T) := by
    unfold logBoxProbe
    apply intervalIntegral.integral_congr
    intro t _
    simp only [phase, mul_comm]
  rw [flatBandAmplitude, intervalIntegral.integral_mul_const, hc,
    logBoxProbe_eq_scaled_continuum (zero_lt_one.trans hT),
    show T * (α * Real.log T) / (2 * Real.pi) = flatBandMass T * α by unfold flatBandMass; ring,
    show flatBandMass T = T * unfoldingScale T by unfold flatBandMass unfoldingScale; ring,
    Complex.ofReal_mul]
  ring

theorem flatTent_eq_sinc (v α : ℝ) :
    tentTransform v α = v ^ 2 * Real.sinc (Real.pi * v * α) ^ 2 := by
  by_cases hv : v = 0
  · simp [hv, tentTransform]
  by_cases ha : α = 0
  · simp [ha, tentTransform]
  have hz : Real.pi * v * α ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hv) ha
  rw [tentTransform, if_neg ha, Real.sinc_of_ne_zero hz]
  field_simp

theorem flatBandAmplitude_norm_sq {T : ℝ} (hT : 1 < T) (α : ℝ) :
    ‖flatBandAmplitude T α‖ ^ 2 = tentTransform (flatBandMass T) α := by
  rw [flatBandAmplitude_eq_continuum hT, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_primeContinuumProbe_eq, mul_pow, sq_abs, sq_abs, flatTent_eq_sinc, mul_assoc]

theorem flatBandAmplitude_frequency_bound {T : ℝ} (hT : 1 < T) (α : ℝ) :
    |α| * ‖flatBandAmplitude T α‖ ≤ 1 / Real.pi := by
  have h := tentTransform_mul_sq_le (flatBandMass T) α
  rw [← flatBandAmplitude_norm_sq hT] at h
  have hs : (|α| * ‖flatBandAmplitude T α‖) ^ 2 ≤ (1 / Real.pi) ^ 2 := by
    rw [mul_pow, sq_abs, div_pow, one_pow]
    nlinarith only [h]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs

theorem flatFilter_continuous (r : ℝ) : Continuous (zeroSumFilter r) := by
  unfold zeroSumFilter
  simp_rw [flatTent_eq_sinc]
  fun_prop

theorem flatFilter_zero (r : ℝ) : zeroSumFilter r 0 = 4 * r ^ 2 := by
  simp [zeroSumFilter_eq, tentTransform]

theorem flatFilter_le (r α : ℝ) : zeroSumFilter r α ≤ 8 * r ^ 2 := by
  unfold zeroSumFilter
  linarith only [tentTransform_le_mass r α, tentTransform_nonneg (2 * r) α]

def flatBandEnergy (T r B : ℝ) : ℝ :=
  (∫ α in Ioo (-B) B, zeroSumFilter r α * ‖flatBandAmplitude T α‖ ^ 2) / flatBandMass T

def flatBandMixed (T r B : ℝ) : ℝ :=
  (∫ α in Ioo (-B) B, zeroSumFilter r α *
    (ordinateSum T (α * Real.log T) * conj (flatBandAmplitude T α)).re) / flatBandMass T

def flatCenteredBandEnergy (T r B : ℝ) : ℝ :=
  (∫ α in Ioo (-B) B, zeroSumFilter r α *
    ‖ordinateSum T (α * Real.log T) - flatBandAmplitude T α‖ ^ 2) / flatBandMass T

theorem flatProjected_continuous (T : ℝ) :
    Continuous (fun α : ℝ => ordinateSum T (α * Real.log T)) := by
  simp_rw [← bandContour_amplitude_eq_ordinateSum]
  unfold GaussianSpectralWindows.amplitude GaussianSpectralWindows.phase
  fun_prop

theorem zeroSumFilterBandEnergy_eq_flat_decomposition (T r B : ℝ) :
    zeroSumFilterBandEnergy T r B =
      flatCenteredBandEnergy T r B + 2 * flatBandMixed T r B - flatBandEnergy T r B := by
  let A := fun α : ℝ => ordinateSum T (α * Real.log T)
  let F := flatBandAmplitude T
  let f := fun α : ℝ => zeroSumFilter r α * ‖A α‖ ^ 2
  let g := fun α : ℝ => zeroSumFilter r α * ‖F α‖ ^ 2
  let h := fun α : ℝ => zeroSumFilter r α * (A α * conj (F α)).re
  have hA : Continuous A := flatProjected_continuous T
  have hF : Continuous F := continuous_flatBandAmplitude T
  have hw := flatFilter_continuous r
  have hi (u : ℝ → ℝ) (hu : Continuous u) : IntegrableOn u (Ioo (-B) B) :=
    hu.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf := hi f (hw.mul (hA.norm.pow 2))
  have hg := hi g (hw.mul (hF.norm.pow 2))
  have hh := hi h (hw.mul (Complex.continuous_re.comp (hA.mul (Complex.continuous_conj.comp hF))))
  have he (α : ℝ) : zeroSumFilter r α * ‖A α - F α‖ ^ 2 = f α + g α - 2 * h α := by
    dsimp only [f, g, h]
    simp only [Complex.sq_norm, Complex.normSq_sub]
    ring
  have hraw : zeroSumFilterBandEnergy T r B = (∫ α in Ioo (-B) B, f α) / flatBandMass T := by
    unfold zeroSumFilterBandEnergy
    change (∫ α in {x : ℝ | B ≤ |x|}ᶜ, zeroSumFilter r α * projectedZeroPower T α) /
      flatBandMass T = _
    rw [show {x : ℝ | B ≤ |x|}ᶜ = Ioo (-B) B by ext x; simp [abs_lt]]
    simp only [f, A, projectedZeroPower, bandContour_amplitude_eq_ordinateSum]
  rw [hraw]
  change _ = (∫ α in Ioo (-B) B, zeroSumFilter r α * ‖A α - F α‖ ^ 2) /
    flatBandMass T +
    2 * ((∫ α in Ioo (-B) B, h α) / flatBandMass T) - (∫ α in Ioo (-B) B, g α) / flatBandMass T
  simp_rw [he]
  have hfg : IntegrableOn (fun α => f α + g α) (Ioo (-B) B) := hf.add hg
  rw [integral_sub hfg (hh.const_mul 2), integral_add hf hg, integral_const_mul]
  ring

end RiemannResearch.Analysis.MontgomeryPrimeTrace
