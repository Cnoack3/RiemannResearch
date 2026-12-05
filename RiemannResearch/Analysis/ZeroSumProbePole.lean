/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroSumProbe

/-! # The main pole in the explicit formula for the sharp prime probe

The Mellin transform evaluated at s = 1 integrates the multiplier against
the smooth cutoff. The cutoff equals the sharp log interval except on two
sets of total length at most 2/N. After unfolding, the main pole therefore
agrees with the continuum sinc amplitude up to a term uniformly bounded by
4/(T log T) at every real frequency.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace

theorem mangoldtLogWindow_mem (N : ℕ) (v : ℝ) : mangoldtLogWindow N v ∈ Icc 0 1 := by
  unfold mangoldtLogWindow
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem mangoldtLogWindow_plateau {N : ℕ} (hN : 2 ≤ N) {v : ℝ}
    (hv : (N : ℝ)⁻¹ ≤ v) (hv' : v ≤ Real.log N) : mangoldtLogWindow N v = 1 := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hv₀ : 0 ≤ v := (inv_nonneg.mpr hN₀.le).trans hv
  have h₁ : 1 ≤ ((N : ℝ)+1) * (Real.exp v - 1) := calc
    1 = (N : ℝ) * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hN₀.ne').symm
    _ ≤ ((N : ℝ)+1) * v := mul_le_mul (by linarith) hv (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp v]) (by positivity)
  have he := Real.exp_le_exp.mpr hv'
  rw [Real.exp_log hN₀] at he
  have h₂ : 1 ≤ (N : ℝ) + 1 - Real.exp v := by linarith
  rw [mangoldtLogWindow, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂, mul_one]

private theorem taper_norm_integral {f : ℝ → ℂ} {B a b : ℝ}
    (hf : ∀ v, ‖f v‖ ≤ B) (hab : a ≤ b) :
    ‖∫ v in a..b, f v‖ ≤ B * (b-a) := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (fun v _ => hf v))

/-- The sharp log integral approximates the transform at s=1 with uniform
error controlled by the lengths of the two transition intervals. -/
theorem mangoldtMellin_one_error {N : ℕ} (hN : 2 ≤ N) {L B : ℝ}
    (hbL : Real.log N ≤ L) (hLc : L ≤ Real.log ((N : ℝ)+1))
    {f : ℝ → ℂ} (hf : Continuous f) (hB : ∀ v, ‖f v‖ ≤ B) :
    ‖mangoldtMellin N f 1 - ∫ v in (0 : ℝ)..L, f v‖ ≤ B * (2/(N : ℝ)) := by
  let a : ℝ := (N : ℝ)⁻¹
  let b : ℝ := Real.log N
  let c : ℝ := Real.log ((N : ℝ)+1)
  let g (v : ℝ) := (mangoldtLogWindow N v : ℂ) * f v
  let d (v : ℝ) := g v - f v
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have ha : 0 ≤ a := inv_nonneg.mpr hN₀.le
  have hab : a ≤ b := by
    have ha' : (N : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hN₀ (by norm_num)).2 hNR
    dsimp [a, b]
    norm_num at ha'
    linarith [Real.one_sub_inv_le_log_of_pos hN₀]
  have hc : c-b ≤ a := by
    dsimp only [a, b, c]
    rw [← Real.log_div (by positivity : (N : ℝ)+1 ≠ 0) hN₀.ne']
    calc
      _ ≤ ((N : ℝ)+1)/N - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = _ := by field_simp [hN₀.ne'] <;> ring
  have hg : Continuous g :=
    (Complex.continuous_ofReal.comp (mangoldtLogWindow_contDiff N).continuous).mul hf
  have hd : Continuous d := hg.sub hf
  have hgB (v : ℝ) : ‖g v‖ ≤ B := by
    obtain ⟨h₀,h₁⟩ := mangoldtLogWindow_mem N v
    rw [show g v = (mangoldtLogWindow N v : ℂ) * f v from rfl, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (hB v)
  have hdB (v : ℝ) : ‖d v‖ ≤ B := by
    obtain ⟨h₀,h₁⟩ := mangoldtLogWindow_mem N v
    have he : d v = ((mangoldtLogWindow N v - 1 : ℝ) : ℂ) * f v := by
      simp only [d, g, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₁)]
    have hh : -(mangoldtLogWindow N v - 1) ≤ 1 := by linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (hB v)
  have hs : Function.support g ⊆ Ioc 0 c := by
    intro v hv
    have hw : mangoldtLogWindow N v ≠ 0 := fun h => hv (by simp [g,h])
    constructor
    · exact lt_of_not_ge (fun h => hw (mangoldtLogWindow_of_nonpos N h))
    · by_contra! h
      have he := Real.exp_le_exp.mpr h.le
      rw [show c = Real.log ((N : ℝ)+1) from rfl, Real.exp_log (by positivity)] at he
      exact hw (mangoldtLogWindow_of_large N he)
  have hM : mangoldtMellin N f 1 = ∫ v in (0 : ℝ)..c, g v := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset hs]
    simp only [mangoldtMellin, sub_self, zero_mul, Complex.exp_zero, mul_one, g]
  have hz : (∫ v in a..b, d v) = 0 := by
    calc
      _ = (∫ _v in a..b, (0 : ℂ)) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hab] at hv
        simp [d, g, mangoldtLogWindow_plateau hN hv.1 hv.2]
      _ = _ := by simp
  have hid : mangoldtMellin N f 1 - (∫ v in (0 : ℝ)..L, f v) =
      ((∫ v in (0 : ℝ)..a, d v) + (∫ v in b..L, d v)) + (∫ v in L..c, g v) := by
    have hsplit : (∫ v in (0 : ℝ)..L, d v) =
        (∫ v in (0 : ℝ)..a, d v) + (∫ v in b..L, d v) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hd.intervalIntegrable 0 b) (hd.intervalIntegrable b L),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hd.intervalIntegrable 0 a) (hd.intervalIntegrable a b), hz, add_zero]
    rw [hM, ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 L) (hg.intervalIntegrable L c), ← hsplit,
      show (∫ v in (0 : ℝ)..L, d v) =
        (∫ v in (0 : ℝ)..L, g v) - (∫ v in (0 : ℝ)..L, f v) from
        intervalIntegral.integral_sub (hg.intervalIntegrable 0 L) (hf.intervalIntegrable 0 L)]
    ring
  rw [hid]
  calc
    _ ≤ (‖∫ v in (0 : ℝ)..a, d v‖ + ‖∫ v in b..L, d v‖) + ‖∫ v in L..c, g v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (B*(a-0) + B*(L-b)) + B*(c-L) :=
      add_le_add (add_le_add (taper_norm_integral hdB ha) (taper_norm_integral hdB hbL))
        (taper_norm_integral hgB hLc)
    _ = B*(a+(c-b)) := by ring
    _ ≤ B*(a+a) := mul_le_mul_of_nonneg_left (by linarith) hB₀
    _ = _ := by unfold a; ring

/-- Contribution at s=1 from the simple pole of zeta. -/
def primeProbePole (T u : ℝ) : ℂ := mangoldtMellin ⌊T⌋₊ (primeProbeMultiplier T u) 1

theorem primeProbeMultiplier_integral {T : ℝ} (hT : 1 < T) (u : ℝ) :
    (∫ v in (0 : ℝ)..Real.log T, primeProbeMultiplier T u v) = primeContinuumProbe u := by
  let f (v : ℝ) := Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I * (v : ℂ))
  have he (v : ℝ) : primeProbeMultiplier T u v = ((Real.log T)⁻¹ : ℝ) • f (v / Real.log T) := by
    rw [Complex.real_smul]
    rfl
  change (∫ v in (0 : ℝ)..Real.log T, primeProbeMultiplier T u v) = ∫ v in (0 : ℝ)..1, f v
  simp_rw [he]
  rw [intervalIntegral.integral_smul, intervalIntegral.inv_smul_integral_comp_div,
    zero_div, div_self (Real.log_pos hT).ne']

theorem primeProbePole_error {T : ℝ} (hT : 2 ≤ T) (u : ℝ) :
    ‖primeProbePole T u - primeContinuumProbe u‖ ≤ 4 / (T * Real.log T) := by
  let N := ⌊T⌋₊
  let L := Real.log T
  have hT' : 1 < T := by linarith
  have hL : 0 < L := Real.log_pos hT'
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hTN : T ≤ (N : ℝ)+1 := (Nat.lt_floor_add_one T).le
  have hB (v : ℝ) : ‖primeProbeMultiplier T u v‖ ≤ L⁻¹ := by
    have he : (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I * ((v / Real.log T : ℝ) : ℂ)).re = 0 := by
      simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero]
    rw [primeProbeMultiplier, norm_mul, Complex.norm_exp, he, Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hL.le)]
  have hh := mangoldtMellin_one_error hN (Real.log_le_log hN₀ hNT)
    (Real.log_le_log (by linarith : 0 < T) hTN) (primeProbeMultiplier_contDiff T u).continuous hB
  rw [primeProbeMultiplier_integral hT'] at hh
  refine hh.trans ?_
  calc
    L⁻¹ * (2/(N : ℝ)) ≤ L⁻¹ * (4/T) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
      apply (div_le_div_iff₀ hN₀ (by linarith : 0 < T)).2
      linarith
    _ = _ := by unfold L; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring

end RiemannResearch.Analysis.MontgomeryPrimeTrace
