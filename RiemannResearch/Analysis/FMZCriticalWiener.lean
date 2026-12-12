/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FMZRealCriticalEndpoint
import RiemannResearch.Analysis.FMZCriticalSignedRate
import RiemannResearch.Analysis.FMZGeneralFrequencyAssembly
import RiemannResearch.Analysis.CriticalSobolevOrdinateLaw
import RiemannResearch.Analysis.FMZSmallFrequencyNecessity
import RiemannResearch.Analysis.FMZRealFrequencyEnvelope
import RiemannResearch.Analysis.FMZSignedRowNorm
import RiemannResearch.Analysis.FMZOrdinateBlock
import RiemannResearch.Analysis.FMZCriticalSobolev
import RiemannResearch.Analysis.FMZSmallFrequencySufficiency
import RiemannResearch.Analysis.FMZPrimeQuantitativeEndpoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Absolute Fourier error at the critical FMZ endpoint

In the notation of Ford, Meng and Zaharescu, Theorem 1
(https://arxiv.org/abs/1511.06814), subtract the prime-power multiplier
before taking absolute values. Choosing the phases of a moving test to
align the residuals proves convergence in the Wiener norm. We obtain an
exact punctured small-frequency criterion for this stronger convergence.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.GeneralFrequencyFMZ
open FMZQuantitativeEndpoint FMZCriticalSobolev

variable {d : ℕ}

/-- Allow arbitrary phases, even if they change with the zero cutoff. -/
theorem signedError_tendsto_of_fixed_modulus (α : Fin d → ℝ) (a : Mode d → ℂ)
    (ha : Summable (energy a))
    (hsmall : Tendsto (fun X : ℝ => X * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) X)
      atTop (𝓝 0))
    (b : ℝ → Mode d → ℂ) (hb : ∀ T k, ‖b T k‖ = ‖a k‖) :
    Tendsto (fun T => signedError T (angularFrequency α) (b T)) atTop (𝓝 0) := by
  by_cases hz : ∃ i, α i ≠ 0
  · obtain ⟨i, hi⟩ := hz
    have he (T) : energy (b T) = energy a := by
      funext k
      simp only [energy, hb]
    refine moving_real_FMZ_limit ((2 * Real.pi) * ∑ j, |α j|) |(2 * Real.pi) * α i|
      (by positivity) (abs_pos.mpr (mul_ne_zero (by positivity) hi))
      (fun _ => α) (fun _ => i) b (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun T => by rw [he]; exact ha) ?_ ?_ ?_
    · intro c hc
      apply (clippedMass_tendsto_zero a (angularHom α) (summable_norm_of_energy ha) hc).congr'
      filter_upwards with T
      simp only [clippedMass, hb]
    · simp only [hb]
      have h := (hsmall.comp
        (Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 4))).const_mul 4
      rw [mul_zero] at h
      apply h.congr'
      filter_upwards with T
      change 4 * (Real.log T / 4 * nearZeroMass (angularFrequency α)
        (fun k => ‖a k‖) (Real.log T / 4)) = _
      rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
      rfl
    · simpa only [energyNorm, he, mul_zero] using
        criticalSignedRate_tendsto_zero.const_mul (energyNorm a)
  · have hzero : ∀ i, α i = 0 := by simpa only [not_exists, not_not] using hz
    have hv (k : Mode d) : angularFrequency α k = 0 := by simp [angularFrequency, hzero]
    simp [signedError, hv, centeredOrbitTest, mainMode, orient, ActualZeroOrdinate.sum]

private def align (z : ℂ) : ℂ := if z = 0 then 1 else conj z / ‖z‖

private theorem align_norm (z : ℂ) : ‖align z‖ = 1 := by
  by_cases hz : z = 0
  · simp [align, hz]
  · simp [align, hz, norm_ne_zero_iff.mpr hz]

private theorem align_mul (z : ℂ) : align z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [align, if_neg hz, div_mul_eq_mul_div, mul_comm (conj z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)

/-- The absolute Fourier residual is summable at each positive height. -/
theorem summable_signed_residual {ι : Type*} (u : ι → ℝ) (a : ι → ℂ)
    (ha : Summable (fun k => ‖a k‖)) {T : ℝ} (hT : 0 < T) :
    Summable fun k => ‖a k‖ * ‖signedMode T (u k)‖ := by
  apply (ha.mul_right ((Ncount 0 T : ℝ) / T + 1 / (Real.pi * Real.exp 1))).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (norm_ordinateMode_le hT _) (norm_mainMode_le _)))
    (norm_nonneg _)

/-- Convergence of the sum of the absolute errors after signed subtraction,
with any rational relations in the vector. -/
theorem critical_wiener_error_tendsto (α : Fin d → ℝ) (a : Mode d → ℂ)
    (ha : Summable (energy a))
    (hsmall : Tendsto (fun X : ℝ => X * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) X)
      atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ∑' k, ‖a k‖ * ‖signedMode T (angularFrequency α k)‖)
      atTop (𝓝 0) := by
  let b := fun T k => (‖a k‖ : ℂ) * align (signedMode T (angularFrequency α k))
  have hb (T k) : ‖b T k‖ = ‖a k‖ := by simp [b, align_norm]
  apply Filter.tendsto_ofReal_iff.mp
  rw [Complex.ofReal_zero]
  apply (signedError_tendsto_of_fixed_modulus α a ha hsmall b hb).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hs : Summable (fun k => ‖b T k‖) := by
    simpa only [hb] using summable_norm_of_energy ha
  rw [signedError_eq_tsum hT _ _ hs, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  simp only [b, mul_assoc, align_mul, Complex.ofReal_mul]

/-- For this one Fourier modulus profile the punctured mass condition is
also necessary for absolute convergence of the signed residuals to zero. -/
theorem critical_wiener_error_iff (α : Fin d → ℝ) (a : Mode d → ℂ)
    (ha : Summable (energy a)) :
    Tendsto (fun T : ℝ => ∑' k, ‖a k‖ * ‖signedMode T (angularFrequency α k)‖)
        atTop (𝓝 0) ↔
      Tendsto (fun X : ℝ => X * nearZeroMass (angularFrequency α) (fun k => ‖a k‖) X)
        atTop (𝓝 0) := by
  refine ⟨fun h => ?_, critical_wiener_error_tendsto α a ha⟩
  obtain ⟨s, hs, hlow⟩ := exists_ordinate_small_frequency_lower
  let v := angularFrequency α
  let c := s / 2
  let b := 1 / (Real.pi * Real.exp 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hlim : Tendsto (fun X : ℝ =>
      (∑' k, ‖a k‖ * ‖signedMode (Real.exp X) (v k)‖) / c) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_div] using (h.comp Real.tendsto_exp_atTop).div_const c
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    apply mul_nonneg hX
    exact tsum_nonneg fun k => by split_ifs <;> simp
  filter_upwards [hlow, eventually_ge_atTop (b / c), eventually_ge_atTop (0 : ℝ)] with X hX hb hpos
  have hb' : b ≤ c * X := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hb
  have hsum := summable_signed_residual v a (summable_norm_of_energy ha) (Real.exp_pos X)
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm _ c, ← mul_assoc, nearZeroMass, ← tsum_mul_left]
  apply Real.tsum_le_of_sum_le
  · intro k
    apply mul_nonneg (mul_nonneg hc.le hpos)
    split_ifs <;> simp
  · intro t
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (hsum.sum_le_tsum t (fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    change c * X * (if 0 < |v k| ∧ |v k| ≤ Real.exp (-X) then ‖a k‖ else 0) ≤
      ‖a k‖ * ‖signedMode (Real.exp X) (v k)‖
    split_ifs with hk
    · rw [mul_comm (c * X)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hu : ‖ordinateMode (Real.exp X) (v k)‖ ≤ ‖signedMode (Real.exp X) (v k)‖ + b := by
        calc
          _ = ‖signedMode (Real.exp X) (v k) + mainMode (v k)‖ := by simp [signedMode]
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_mainMode_le _))
      have hl := hX _ hk.1 hk.2
      change s / 2 * X ≤ _
      dsimp [c] at hb'
      linarith only [hl, hu, hb']
    · rw [mul_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

end RiemannResearch.Analysis.GeneralFrequencyFMZ
