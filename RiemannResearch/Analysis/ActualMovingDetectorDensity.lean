/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualMovingDetectorFMZ
import RiemannResearch.Analysis.ActualMovingSlopeTwoDetector
import RiemannResearch.Analysis.ActualInghamSharpDensity
import RiemannResearch.Analysis.ActualSelbergIngham
import RiemannResearch.Analysis.ActualPrimeTorusFMZRate
import RiemannResearch.Analysis.ActualRationalFMZRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One shrinking detector for the global FMZ estimates

Source: user-provided FMZ detector proposal. The rational joint band
and the unrestricted moving Fourier synthesis use the same open input.
In the global density argument three logarithms are paid at the switch.
The resulting full-strip exponent stays below 4/3.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The sharp unconditional Ingham bound supplies the far strip as soon
as the exponent gap pays three logarithms. Equality is admissible. -/
theorem MovingSlopeTwoExcess.uniform {B a : ℝ} (hd : MovingSlopeTwoExcess B)
    (hB : 0 ≤ B) (ha : a ≤ 4 / 3) (hgap : 3 ≤ (4 / 3 - a) * B) :
    UniformSelbergDensity a := by
  obtain ⟨C, hC, hc⟩ := hd.count hB
  obtain ⟨F, hF, hi⟩ := exists_ingham_density_sharp_log_profile
  have h : ∀ᶠ T : ℝ in atTop, SelbergDensityBound T (max C F) a := by
    filter_upwards [hc, eventually_ge_atTop (Real.exp 16), eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
      with T hnear hT ht hL hcap
    intro σ hs
    have ht0 := zero_lt_one.trans ht
    have hl := zero_lt_one.trans_le hL
    have hp := Real.rpow_nonneg ht0.le (1 - a * (σ - 1 / 2))
    rcases le_total ((σ - 1 / 2) * Real.log T) (B * Real.log (Real.log T)) with hcut | hcut
    · rw [← mul_div_assoc] at hcap
      have htq := ((le_div_iff₀ hl).mpr hcut).trans hcap
      apply (hnear σ ⟨hs.1, by linarith only [htq]⟩ hcut).trans
      have hb : 2 * (1 - σ) ≤ 1 - a * (σ - 1 / 2) := by
        linarith only [mul_nonneg (sub_nonneg.mpr (show a ≤ 2 by linarith only [ha]))
          (sub_nonneg.mpr hs.1)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le hb) hC).trans
          (mul_le_mul_of_nonneg_right (le_max_left C F) hp)) hl.le
    · let r := 3 * (1 - σ) / (2 - σ)
      have hr : r ≤ 1 - 4 / 3 * (σ - 1 / 2) := by
        have h := ingham_exponent_add_gap_le (a := 4 / 3) (η := 0) le_rfl le_rfl
          (σ := σ) ⟨by simpa using hs.1, hs.2⟩
        unfold r
        linarith only [h]
      have hk : (Real.log T) ^ ((3 : ℝ) + r) ≤ (Real.log T) ^ (4 : ℕ) := by
        apply (Real.rpow_le_rpow_of_exponent_le hL (show 3 + r ≤ (4 : ℝ) by
          linarith only [hr, hs.1])).trans_eq
        norm_cast
      have hpay : T ^ r * (Real.log T) ^ (3 : ℕ) ≤ T ^ (1 - a * (σ - 1 / 2)) := by
        rw [Real.rpow_def_of_pos ht0, ← Real.rpow_natCast _ 3,
          Real.rpow_def_of_pos hl, ← Real.exp_add, Real.rpow_def_of_pos ht0]
        apply Real.exp_le_exp.mpr
        push_cast
        linarith only [mul_le_mul_of_nonneg_left hr hl.le,
          mul_le_mul_of_nonneg_left hcut (sub_nonneg.mpr ha),
          mul_le_mul_of_nonneg_right hgap (Real.log_nonneg hL)]
      apply (hi T hT σ hs).trans
      calc
        F * T ^ r * (Real.log T) ^ ((3 : ℝ) + r) ≤ F * T ^ r * (Real.log T) ^ (4 : ℕ) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        _ = F * (T ^ r * (Real.log T) ^ (3 : ℕ)) * Real.log T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpay hF.le).trans
            (mul_le_mul_of_nonneg_right (le_max_right C F) hp)) hl.le
  obtain ⟨H, hH⟩ := eventually_atTop.1 h
  exact ⟨max C F, max 2 H, hC.trans (le_max_left _ _),
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _),
    fun T hT => hH T ((le_max_right _ _).trans hT)⟩

/-- The detector for q = 1 also gives a one-log density estimate
strictly stronger in slope than the historical quarter input. -/
theorem MovingSlopeTwoExcess.global_of_fmz_one
    (hd : MovingSlopeTwoExcess (75 / 14)) : UniformSelbergDensity (58 / 75) :=
  hd.uniform (by norm_num) (by norm_num) (by norm_num)

theorem tendsto_moving_rational_fourier_remainder_of_moving_detector {ι : Type*}
    (a : ℝ → ι → ℂ) (n m : ℝ → ι → ℕ)
    (hn : ∀ T i, 1 ≤ n T i) (hm : ∀ T i, 1 ≤ m T i)
    (ha : ∀ T, Summable (fun i => ‖a T i‖ * rationalModeWeight (n T i) (m T i) ^ 2))
    (hsmall : Tendsto (fun T : ℝ =>
      Fourier.weightedFourierMass (a T)
        (fun i => rationalModeWeight (n T i) (m T i) ^ 2) / Real.log T) atTop (𝓝 0))
    (hd : MovingSlopeTwoExcess (75 / 14)) :
    Tendsto (fun T : ℝ =>
      Fourier.weightedFourierPairing (a T)
        (fun i => centeredRationalOrdinate T (n T i) (m T i) / (T : ℂ)) -
      Fourier.weightedFourierPairing (a T)
        (fun i => rationalFMZMain (n T i) (m T i))) atTop (𝓝 0) :=
  tendsto_moving_rational_fourier_remainder a n m hn hm ha hsmall
    (by norm_num : (0 : ℝ) < 58 / 75) hd.global_of_fmz_one

theorem tendsto_moving_rational_fourier_remainder_of_short_detector {ι : Type*}
    (a : ℝ → ι → ℂ) (n m : ℝ → ι → ℕ)
    (hn : ∀ T i, 1 ≤ n T i) (hm : ∀ T i, 1 ≤ m T i)
    (ha : ∀ T, Summable (fun i => ‖a T i‖ * rationalModeWeight (n T i) (m T i) ^ 2))
    (hsmall : Tendsto (fun T : ℝ =>
      Fourier.weightedFourierMass (a T)
        (fun i => rationalModeWeight (n T i) (m T i) ^ 2) / Real.log T) atTop (𝓝 0))
    (hd : MovingSlopeTwoExcess (13 / 7)) :
    Tendsto (fun T : ℝ =>
      Fourier.weightedFourierPairing (a T)
        (fun i => centeredRationalOrdinate T (n T i) (m T i) / (T : ℂ)) -
      Fourier.weightedFourierPairing (a T)
        (fun i => rationalFMZMain (n T i) (m T i))) atTop (𝓝 0) :=
  tendsto_moving_rational_fourier_remainder a n m hn hm ha hsmall
    (by norm_num : (0 : ℝ) < 13 / 15) hd.thirteen_fifteenths

#print axioms MovingSlopeTwoExcess.global_of_fmz_one
#print axioms tendsto_moving_rational_fourier_remainder_of_moving_detector

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.ActualPrimeTorusFMZ
open ActualZeroOrdinate PrimePhaseTorus PrimeTorusHaar

theorem tendsto_moving_fourierSeries_remainder_of_moving_detector {ι : Type*}
    (P : ℝ → Finset ℕ) (a : ℝ → ι → ℂ) (k : ℝ → ι → ℕ → ℤ)
    (hP : ∀ T p, p ∈ P T → p.Prime)
    (ha : ∀ T, Summable (fun i => ‖a T i‖ * primeModeWeight (P T) (k T i) ^ 2))
    (hsmall : Tendsto (fun T : ℝ =>
      Fourier.weightedFourierMass (a T)
        (fun i => primeModeWeight (P T) (k T i) ^ 2) / Real.log T) atTop (𝓝 0))
    (hd : MovingSlopeTwoExcess (75 / 14)) :
    Tendsto (fun T : ℝ =>
      (sampleFunctional (P T) T
          (fourierSeries (a T) (fun i => fun p : P T => k T i p)) -
        (Ncount 0 T : ℂ) * haarIntegral
          (fourierSeries (a T) (fun i => fun p : P T => k T i p))) / (T : ℂ) -
      haarIntegral (fourierSeries (a T) (fun i => fun p : P T => k T i p) *
        primeDensity (P T))) atTop (𝓝 0) :=
  tendsto_moving_fourierSeries_remainder P a k hP ha hsmall
    (by norm_num : (0 : ℝ) < 58 / 75) hd.global_of_fmz_one

theorem tendsto_moving_fourierSeries_remainder_of_short_detector {ι : Type*}
    (P : ℝ → Finset ℕ) (a : ℝ → ι → ℂ) (k : ℝ → ι → ℕ → ℤ)
    (hP : ∀ T p, p ∈ P T → p.Prime)
    (ha : ∀ T, Summable (fun i => ‖a T i‖ * primeModeWeight (P T) (k T i) ^ 2))
    (hsmall : Tendsto (fun T : ℝ =>
      Fourier.weightedFourierMass (a T)
        (fun i => primeModeWeight (P T) (k T i) ^ 2) / Real.log T) atTop (𝓝 0))
    (hd : MovingSlopeTwoExcess (13 / 7)) :
    Tendsto (fun T : ℝ =>
      (sampleFunctional (P T) T
          (fourierSeries (a T) (fun i => fun p : P T => k T i p)) -
        (Ncount 0 T : ℂ) * haarIntegral
          (fourierSeries (a T) (fun i => fun p : P T => k T i p))) / (T : ℂ) -
      haarIntegral (fourierSeries (a T) (fun i => fun p : P T => k T i p) *
        primeDensity (P T))) atTop (𝓝 0) :=
  tendsto_moving_fourierSeries_remainder P a k hP ha hsmall
    (by norm_num : (0 : ℝ) < 13 / 15) hd.thirteen_fifteenths

#print axioms tendsto_moving_fourierSeries_remainder_of_moving_detector

end RiemannResearch.Analysis.ActualPrimeTorusFMZ
