/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeXiResolventReadings
import RiemannResearch.RH.DigammaAsymptotic
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Positive real part of the xi logarithmic derivative on the RH half-plane

For The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/deficit.html#stride.
These estimates use the repository’s multiplicity conventions for the signed expansion.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open RiemannResearch.RH.DigammaAsymptotic
open RiemannResearch.Analysis.XiPrimeDividedDifferences

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

theorem airy_xi_ne_zero (hRH : RiemannHypothesis) {w : ℂ} (hw : 1 / 2 < w.re) :
    xi w ≠ 0 := by
  intro hw0
  exact hw.ne' (Zeta23.RH_implies_on_line hRH ((xi_eq_zero_iff w).mp hw0))

/-- On the whole open half-plane to the right of the critical line, the
actual contour sum has nonnegative real part, counting multiplicity. -/
theorem airy_xi_re_nonneg (hRH : RiemannHypothesis) {w : ℂ} (hw : 1 / 2 < w.re) :
    0 ≤ (logDeriv xi w).re := by
  rw [re_logDeriv_xi_eq_tsum (airy_xi_ne_zero hRH hw)]
  apply tsum_nonneg
  intro ρ
  have hρ : IsNontrivialZero (ρ : ℂ) := ρ.property
  have hpos : 0 ≤ w.re - (ρ : ℂ).re := by
    rw [Zeta23.RH_implies_on_line hRH hρ]
    exact sub_nonneg.mpr hw.le
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hpos (Complex.normSq_nonneg _))

private theorem airy_digamma_upper {x : ℝ} (hx : 1 ≤ x) :
    (Complex.digamma (x : ℂ)).re ≤ Real.log x - 1 / (2 * x) := by
  have hx0 : 0 < x := by linarith
  have he : 12 * x ^ 2 ≤ 120 * x ^ 4 := by
    calc
      _ ≤ 120 * x ^ 2 := by nlinarith [sq_nonneg x]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num : 2 ≤ 4))
        (by norm_num)
  have hh := one_div_le_one_div_of_le (by positivity : 0 < 12 * x ^ 2) he
  linarith only [(re_digamma_bernoulli_bounds hx0).2, hh]

private theorem airy_log_lower {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith only [h]

private theorem airy_log_pi_two : (4:ℝ) / 3 ≤ Real.log Real.pi + Real.log 2 := by
  have hπ := Real.log_le_log (by norm_num : (0:ℝ) < 3) Real.pi_gt_three.le
  have h3 : Real.log 3 = Real.log (3/2) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (3:ℝ)/2 ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  have h2 := airy_log_lower (by norm_num : (0:ℝ) < 2)
  have h32 := airy_log_lower (by norm_num : (0:ℝ) < 3/2)
  norm_num at h2 h32
  linarith only [hπ, h3, h2, h32]

/-- An explicit real-axis bound with no zero-distribution premise. -/
theorem airy_xi_re_upper {s : ℝ} (hs : 3 ≤ s) :
    (logDeriv xi (s : ℂ)).re ≤ Real.log s / 2 := by
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hsc : 1 < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs1
  have hc : 0 < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs0
  have hne : (s : ℂ) ≠ 1 := by
    intro h
    rw [h] at hsc
    norm_num at hsc
  have hz : (logDeriv riemannZeta (s : ℂ)).re ≤ 0 := by
    have hp : 0 ≤ ∑' n : ℕ, realPrimeCoeff s n := by
      apply tsum_nonneg
      intro n
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [(realPrimeCoeff_hasSum hs1).tsum_eq] at hp
    linarith only [hp]
  have he : Lfn (s : ℂ) =
      ((-Real.log Real.pi / 2 + (1/2) * (Complex.digamma ((s/2 : ℝ) : ℂ)).re +
        1 / s + 1 / (s - 1) : ℝ) : ℂ) := by
    have hd := digamma_ofReal_eq_re (s/2)
    push_cast at hd
    rw [Lfn_eq_digamma hc]
    push_cast
    rw [← hd]
  rw [logDeriv_xi_eq hc hne (riemannZeta_ne_zero_of_one_lt_re hsc), he,
    Complex.add_re, Complex.ofReal_re]
  have hd := airy_digamma_upper (by linarith : 1 ≤ s / 2)
  rw [Real.log_div hs0.ne' (by norm_num : (2:ℝ) ≠ 0),
    show 2 * (s / 2) = s by ring] at hd
  have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) hs
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (by linarith : 2 ≤ s - 1)
  linarith only [hd, h1, h2, hz, airy_log_pi_two]

end RiemannResearch.RH.Burnol.PrimeAiryGrid
