/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroSumFilterBand
import RiemannResearch.Analysis.TruncatedPrimeCountingWindow
import RiemannResearch.Analysis.ActualZeroAbelPairing

/-! # Projected Fourier power from the signed prime rectangle

Take the inclusive right limit of the complete Landau contour at frequency
zero. Abel integration against the phase at the requested frequency recovers
every projected occurrence, even at a singular upper endpoint. This avoids
introducing the weight exp(u(β−1/2)) that a marked rectangle would assign
to a root of real part β. The identity holds at every real frequency.

Truncating the Euler series on the right edge at X costs at most 1/(πX)
in the prefix, uniformly in height. This is less than half a count for
every positive integral X, so rounding the prefix recovers the count
exactly. Without rounding we give a quantitative amplitude bound. In both
cases the other sides of the signed contour remain in the expression.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy PrimeCountingWindow PositiveGapFourierTruncation
  MontgomeryPositiveGap ZeroOrdinate IntegratedCountingPairing ActualZeroAbelPairing

theorem bandContour_base : cutoff 1 = ∅ := by
  ext ρ
  constructor
  · intro h
    obtain ⟨hz,hp,hu⟩ := mem_cutoff.mp h
    exact ((one_lt_im_of_positive_zero hz hp).not_ge hu).elim
  · simp

theorem bandContour_prefix_eq_count (t : ℝ) : primePrefix 1 t = (Ncount 0 t : ℝ) :=
  primePrefix_eq_count zero_lt_one bandContour_base t

/-- Nearest integer to the signed prefix after truncating the prime series on one edge. -/
def roundedTruncatedPrimePrefix (X : ℕ) (t : ℝ) : ℝ := (⌊truncatedPrefix X 1 t + 1/2⌋₊ : ℕ)

theorem roundedTruncatedPrimePrefix_eq {X : ℕ} (hX : 1 ≤ X) :
    roundedTruncatedPrimePrefix X = primePrefix 1 := by
  funext t
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hπ : 2 < Real.pi*(X:ℝ) := lt_of_lt_of_le (by linarith [Real.pi_gt_three] : 2 < Real.pi)
    (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hX')])
  have hsmall : 1/(Real.pi*(X:ℝ)) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) hπ
  obtain ⟨hl,hr⟩ := abs_lt.mp ((abs_truncatedPrefix_sub_count_le hX zero_lt_one
    bandContour_base t).trans_lt hsmall)
  have hfloor : ⌊truncatedPrefix X 1 t + 1/2⌋₊ = Ncount 0 t := by
    apply Nat.floor_eq_on_Ico
    constructor <;> linarith
  rw [roundedTruncatedPrimePrefix, hfloor, bandContour_prefix_eq_count]

/-- Derivative in height of the projected Fourier phase. -/
def ordinateWaveDerivative (u t : ℝ) : ℂ := ZeroOrdinate.phase u t * ((u:ℂ)*Complex.I)

theorem hasDerivAt_ordinateWave (u t : ℝ) :
    HasDerivAt (ZeroOrdinate.phase u) (ordinateWaveDerivative u t) t := by
  have h : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) t := Complex.ofRealCLM.hasDerivAt
  have he : ZeroOrdinate.phase u = (fun x : ℝ => Complex.exp ((u:ℂ)*(x:ℂ)*Complex.I)) := by
    funext x
    simp [ZeroOrdinate.phase]
  rw [ordinateWaveDerivative, he]
  simpa only [mul_one] using (((h.const_mul (u:ℂ)).mul_const Complex.I).cexp)

theorem continuous_ordinateWaveDerivative (u : ℝ) : Continuous (ordinateWaveDerivative u) := by
  unfold ordinateWaveDerivative ZeroOrdinate.phase
  fun_prop

/-- Stieltjes pairing with the projected phase in Abel form. -/
def ordinateAbelAmplitude (P : ℝ → ℝ) (T u : ℝ) : ℂ :=
  abelPairing (fun t => (P t : ℂ)) (ZeroOrdinate.phase u) (ordinateWaveDerivative u) 1 T

theorem ordinateAbelAmplitude_congr {T u : ℝ} {P Q : ℝ → ℝ}
    (h : Set.EqOn P Q (Set.uIcc 1 T)) :
    ordinateAbelAmplitude P T u = ordinateAbelAmplitude Q T u := by
  have he : (∫ t in (1:ℝ)..T, (P t:ℂ) * ordinateWaveDerivative u t) =
      (∫ t in (1:ℝ)..T, (Q t:ℂ) * ordinateWaveDerivative u t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg (fun x : ℝ => (x : ℂ) * ordinateWaveDerivative u t) (h ht)
  unfold ordinateAbelAmplitude abelPairing
  dsimp only
  rw [he, h Set.left_mem_uIcc, h Set.right_mem_uIcc]

theorem ordinateAbelAmplitude_add {T u : ℝ} {P Q : ℝ → ℝ}
    (hp : IntervalIntegrable (fun t => (P t:ℂ) * ordinateWaveDerivative u t) volume 1 T)
    (hq : IntervalIntegrable (fun t => (Q t:ℂ) * ordinateWaveDerivative u t) volume 1 T) :
    ordinateAbelAmplitude (fun t => P t + Q t) T u =
      ordinateAbelAmplitude P T u + ordinateAbelAmplitude Q T u := by
  unfold ordinateAbelAmplitude abelPairing
  simp only [Complex.ofReal_add, add_mul]
  rw [intervalIntegral.integral_add hp hq]
  ring

theorem primePrefix_wave_intervalIntegrable {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    IntervalIntegrable (fun t => (primePrefix 1 t:ℂ) * ordinateWaveDerivative u t) volume 1 T := by
  simp_rw [bandContour_prefix_eq_count, Complex.ofReal_natCast]
  have h := count_mul_intervalIntegrable (zero_le_one.trans hT)
    ((continuous_ordinateWaveDerivative u).intervalIntegrable 0 T)
  exact h.mono_set (by rw [uIcc_of_le hT, uIcc_of_le (zero_le_one.trans hT)]
                       exact Icc_subset_Icc zero_le_one le_rfl)

theorem ordinateAbelAmplitude_primePrefix {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    ordinateAbelAmplitude (primePrefix 1) T u = ordinateSum T u := by
  unfold ordinateAbelAmplitude
  simp_rw [bandContour_prefix_eq_count, Complex.ofReal_natCast]
  rw [abelPairing_count_eq_actual_sum_sub zero_le_one hT (fun t _ => hasDerivAt_ordinateWave u t)
    ((continuous_ordinateWaveDerivative u).intervalIntegrable 0 T)]
  simp [ordinateSum, ActualZeroOrdinate.sum, bandContour_base]

theorem bandContour_amplitude_eq_ordinateSum (T α : ℝ) :
    GaussianSpectralWindows.amplitude Finset.univ (ordinateFrequency T) 0 α =
      ordinateSum T (α * Real.log T) := by
  rw [ordinateSum, sum_eq_copies]
  unfold GaussianSpectralWindows.amplitude
  apply Finset.sum_congr rfl
  intro i _
  simp only [zero_add, GaussianSpectralWindows.phase, ZeroOrdinate.phase, ordinateFrequency,
    copyOrdinate, mul_comm, mul_left_comm]

/-- Exact projected power at every α, including |α| > 1. -/
theorem projectedZeroPower_eq_primePrefix {T : ℝ} (hT : 1 ≤ T) (α : ℝ) :
    projectedZeroPower T α = ‖ordinateAbelAmplitude (primePrefix 1) T (α * Real.log T)‖^2 := by
  rw [ordinateAbelAmplitude_primePrefix hT, projectedZeroPower,
    bandContour_amplitude_eq_ordinateSum]

/-- Power in the specified band from a cumulative signed contour reading. -/
def contourFilterBandEnergy (P : ℝ → ℝ) (T r B : ℝ) : ℝ :=
  (∫ α in {α : ℝ | B ≤ |α|}ᶜ, zeroSumFilter r α * ‖ordinateAbelAmplitude P T (α * Real.log T)‖^2) /
    (T * Real.log T / (2 * Real.pi))

theorem contourFilterBandEnergy_primePrefix {T : ℝ} (hT : 1 ≤ T) (r B : ℝ) :
    contourFilterBandEnergy (primePrefix 1) T r B = zeroSumFilterBandEnergy T r B := by
  unfold contourFilterBandEnergy zeroSumFilterBandEnergy
  simp_rw [projectedZeroPower_eq_primePrefix hT]
  rfl

theorem contourFilterBandEnergy_rounded {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT : 1 ≤ T) (r B : ℝ) :
    contourFilterBandEnergy (roundedTruncatedPrimePrefix X) T r B =
      zeroSumFilterBandEnergy T r B := by
  rw [roundedTruncatedPrimePrefix_eq hX, contourFilterBandEnergy_primePrefix hT]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
