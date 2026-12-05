/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroSumProbePole
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The dual pole in the explicit formula for the sharp prime probe

The sharp Mellin integral approximates the transform on the half-plane
Re s ≤ 1, uniformly in the imaginary part and the probe frequency. This
estimate for a single argument does not permit summing its error over all
zeros. We apply it at s = 0 to isolate the dual pole to first order.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace

/-- Exponent on the unit log interval after rescaling the sharp Mellin integral. -/
def primeProbeExponent (T u : ℝ) (s : ℂ) : ℂ :=
  (s - 1) * (Real.log T : ℂ) + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I

/-- Transform obtained using the sharp cutoff in the spatial integral. -/
def primeProbeSharpMellin (T u : ℝ) (s : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (primeProbeExponent T u s * (x : ℂ))

theorem primeProbeSharpMellin_mul (T u : ℝ) (s : ℂ) :
    primeProbeSharpMellin T u s * primeProbeExponent T u s =
      Complex.exp (primeProbeExponent T u s) - 1 := by
  by_cases hz : primeProbeExponent T u s = 0
  · simp [hz]
  rw [primeProbeSharpMellin, integral_exp_mul_complex hz]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_one, mul_zero, Complex.exp_zero,
    div_mul_cancel₀ _ hz]

theorem primeProbeMellin_sharp_error {T : ℝ} (hT : 2 ≤ T) (u : ℝ) {s : ℂ} (hs : s.re ≤ 1) :
    ‖mangoldtMellin ⌊T⌋₊ (primeProbeMultiplier T u) s - primeProbeSharpMellin T u s‖ ≤
      4 / (T * Real.log T) := by
  let L := Real.log T
  let N := ⌊T⌋₊
  let w := primeProbeExponent T u s
  let f (x : ℝ) := Complex.exp (w * (x : ℂ))
  let g (v : ℝ) := L⁻¹ • f (|v| / L)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := by linarith
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hTN : T ≤ (N : ℝ)+1 := (Nat.lt_floor_add_one T).le
  have hw : w.re ≤ 0 := by
    simpa only [w, primeProbeExponent, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, zero_mul, mul_zero,
      sub_zero, add_zero] using (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hL.le)
  have hg : Continuous g := by unfold g f; fun_prop
  have hgB (v : ℝ) : ‖g v‖ ≤ L⁻¹ := by
    have he : (w * ((|v| / L : ℝ) : ℂ)).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hw (by positivity)
    rw [show g v = L⁻¹ • Complex.exp (w * ((|v| / L : ℝ) : ℂ)) from rfl, norm_smul,
      Complex.norm_exp, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hL.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hL.le) (Real.exp_le_one_iff.mpr he)
  have heq (v : ℝ) (hv : 0 ≤ v) :
      g v = primeProbeMultiplier T u v * Complex.exp ((s-1)*(v : ℂ)) := by
    have he : w * ((v / L : ℝ) : ℂ) =
        ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I * ((v / L : ℝ) : ℂ) + (s-1)*(v : ℂ) := by
      change ((s-1)*(L : ℂ) + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) * _ = _
      rw [Complex.ofReal_div]
      field_simp [hLC] <;> ring
    simp only [g, f, abs_of_nonneg hv, Complex.real_smul, he, Complex.exp_add,
      primeProbeMultiplier, L, mul_assoc]
  have heM : mangoldtMellin N g 1 = mangoldtMellin N (primeProbeMultiplier T u) s := by
    unfold mangoldtMellin
    congr 1
    funext v
    by_cases hv : 0 ≤ v
    · rw [heq v hv, sub_self, zero_mul, Complex.exp_zero, mul_one, mul_assoc]
    · simp [mangoldtLogWindow_of_nonpos N (le_of_lt (lt_of_not_ge hv))]
  have heI : (∫ v in (0 : ℝ)..L, g v) = primeProbeSharpMellin T u s := calc
    _ = ∫ v in (0 : ℝ)..L, L⁻¹ • f (v / L) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hL.le] at hv
      simp only [g, abs_of_nonneg hv.1]
    _ = _ := by
      rw [intervalIntegral.integral_smul, intervalIntegral.inv_smul_integral_comp_div,
        zero_div, div_self hL.ne'] <;> rfl
  have hh := mangoldtMellin_one_error hN (Real.log_le_log hN₀ hNT)
    (Real.log_le_log (by linarith : 0 < T) hTN) hg hgB
  rw [heM, heI] at hh
  refine hh.trans ?_
  calc
    L⁻¹ * (2/(N : ℝ)) ≤ L⁻¹ * (4/T) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
      apply (div_le_div_iff₀ hN₀ (by linarith : 0 < T)).2
      linarith
    _ = _ := by unfold L; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring

/-- Contribution at s=0 in the explicit formula. -/
def primeProbeDualPole (T u : ℝ) : ℂ := mangoldtMellin ⌊T⌋₊ (primeProbeMultiplier T u) 0

theorem primeProbeDualPole_error {T : ℝ} (hT : 2 ≤ T) (u : ℝ) :
    ‖primeProbeDualPole T u - (((Real.log T)⁻¹ : ℝ) : ℂ)‖ ≤
      (5 + 2*Real.pi*|u|) / (Real.log T)^2 := by
  let L := Real.log T
  let θ := 2*Real.pi*u
  let w := primeProbeExponent T u 0
  let K := primeProbeSharpMellin T u 0
  have hT₀ : 0 < T := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hLT : L ≤ T := Real.log_le_self hT₀.le
  have hw : w = -(L : ℂ) + (θ : ℂ)*Complex.I := by
    simp only [w, primeProbeExponent, zero_sub, neg_mul, one_mul, L, θ]
  have hwr : w.re = -L := by rw [hw]; simp
  have hnorm : L ≤ ‖w‖ := by
    simpa only [hwr, abs_neg, abs_of_pos hL] using Complex.abs_re_le_norm w
  have hθ : |θ| = 2*Real.pi*|u| := by
    rw [show θ = 2*Real.pi*u from rfl, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have hres : (K - ((L⁻¹ : ℝ) : ℂ)) * w = Complex.exp w - ((θ/L : ℝ) : ℂ)*Complex.I := by
    rw [sub_mul, show K * w = Complex.exp w - 1 from primeProbeSharpMellin_mul T u 0,
      hw, Complex.ofReal_inv, Complex.ofReal_div]
    field_simp [hLC] <;> ring
  have hsmall : ‖K - ((L⁻¹ : ℝ) : ℂ)‖ ≤ (1 + |θ|)/L^2 := by
    rw [pow_two, ← div_div]
    apply (le_div_iff₀ hL).2
    calc
      _ ≤ ‖K - ((L⁻¹ : ℝ) : ℂ)‖ * ‖w‖ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = ‖Complex.exp w - ((θ/L : ℝ) : ℂ)*Complex.I‖ := by rw [← norm_mul, hres]
      _ ≤ ‖Complex.exp w‖ + ‖((θ/L : ℝ) : ℂ)*Complex.I‖ := norm_sub_le _ _
      _ = T⁻¹ + |θ|/L := by
        rw [Complex.norm_exp, hwr, Real.exp_neg, show Real.exp L = T from Real.exp_log hT₀,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hL]
      _ ≤ _ := by
        rw [add_div, one_div]
        exact add_le_add ((inv_le_inv₀ hT₀ hL).2 hLT) le_rfl
  have hp : ‖primeProbeDualPole T u - K‖ ≤ 4/(T*L) :=
    primeProbeMellin_sharp_error hT u (by norm_num)
  change ‖primeProbeDualPole T u - ((L⁻¹ : ℝ) : ℂ)‖ ≤ (5 + 2*Real.pi*|u|)/L^2
  calc
    _ ≤ ‖primeProbeDualPole T u - K‖ + ‖K - ((L⁻¹ : ℝ) : ℂ)‖ := by
      simpa only [dist_eq_norm] using dist_triangle (primeProbeDualPole T u) K ((L⁻¹ : ℝ) : ℂ)
    _ ≤ 4/(T*L) + (1 + |θ|)/L^2 := add_le_add hp hsmall
    _ ≤ 4/L^2 + (1 + |θ|)/L^2 := by
      apply add_le_add _ le_rfl
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hLT hL.le)
    _ = _ := by rw [hθ]; ring

end RiemannResearch.Analysis.MontgomeryPrimeTrace
