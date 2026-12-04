/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroReciprocalNumerics
import RiemannResearch.Analysis.ActualZeroReciprocalQuartet
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.RH.ParetoHorizontalZeroBridge
import RiemannResearch.RH.DigammaAsymptotic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit starting heights for the prime Mellin detector

A lower bound for log π places the actual all-sign reciprocal constant below
231/5000. The singleton and quartet estimates then give an explicit empty
starting cutoff and an interval on which every horizontal prime charge is zero.
-/

noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.ActualZeroReciprocalConstant

open ActualZeroOrdinate ActualZeroHorizontalEnergy ActualZeroCoshMass
open RiemannResearch.RH.ParetoHorizontalZeroBridge

theorem log_pi_lower : (1144729 / 1000000 : ℝ) < Real.log Real.pi := by
  have hp := Real.pi_gt_d6
  have he := Real.exp_one_lt_d9
  have hx := Real.exp_bound (x := (144729 / 1000000 : ℝ)) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ] at hx
  have hsmall : Real.exp (144729 / 1000000 : ℝ) ≤ 115572633 / 100000000 := by
    linarith only [(abs_le.mp hx).2]
  have hone : Real.exp 1 ≤ 2718281829 / 1000000000 := by linarith
  apply (Real.lt_log_iff_exp_lt Real.pi_pos).mpr
  rw [show (1144729 / 1000000 : ℝ) = 1 + 144729 / 1000000 by norm_num, Real.exp_add]
  calc
    _ ≤ (2718281829 / 1000000000 : ℝ) * (115572633 / 100000000) :=
      mul_le_mul hone hsmall (Real.exp_pos _).le (by norm_num)
    _ < Real.pi := by linarith

/-- The Bernoulli bound for H₁₆ uses only sixteen rational summands. -/
theorem euler_gamma_upper : Real.eulerMascheroniConstant < 577216 / 1000000 := by
  have h := RiemannResearch.RH.DigammaAsymptotic.harmonic_bernoulli_lower 16 (by norm_num)
  have hl : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 4 using 1 <;> norm_num
  norm_num [harmonic, Finset.sum_range_succ] at h
  rw [hl] at h
  linarith only [h, Real.log_two_gt_d9]

theorem reciprocalConstant_lt_231_div_5000 : reciprocalConstant < 231 / 5000 := by
  have hl : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  unfold reciprocalConstant
  rw [hl]
  linarith only [log_pi_lower, Real.log_two_gt_d9,
    euler_gamma_upper]

/-- Every actual zero, with either ordinate sign, lies beyond this squared height. -/
theorem twenty_lt_ordinate_sq (z : ActualZero) : 20 < (z : ℂ).im ^ 2 := by
  classical
  have hs := (ordinateInverseSquareTerm_summable.sum_le_tsum ({z} : Finset ActualZero)
    (fun y _ => ordinateInverseSquareTerm_nonneg y)).trans ordinateInverseSquareSum_le_constant
  simp only [Finset.sum_singleton] at hs
  change (zeroMult (z : ℂ) : ℝ) / (1 + (z : ℂ).im ^ 2) ≤ reciprocalConstant at hs
  have hm : (1 : ℝ) ≤ (zeroMult (z : ℂ) : ℝ) := by
    exact_mod_cast zetaSeam.one_le_mult (z : ℂ) z.property
  have hd : 0 < 1 + (z : ℂ).im ^ 2 := by positivity
  have hs' := (div_le_iff₀ hd).mp hs
  have hr := mul_lt_mul_of_pos_right reciprocalConstant_lt_231_div_5000 hd
  nlinarith only [hs', hr, hm]

/-- An explicit empty lower cutoff for all signed prime-prefix identities. -/
theorem cutoff_one_empty : cutoff 1 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro ρ hρ
  obtain ⟨hz, hi, hi'⟩ := mem_cutoff.mp hρ
  have h := twenty_lt_ordinate_sq (⟨ρ, hz⟩ : ActualZero)
  change 20 < ρ.im ^ 2 at h
  have h2 := pow_le_pow_left₀ hi.le hi' 2
  nlinarith only [h,h2]

/-- Unconditional horizontal exclusion through 9.25 from the all-sign reciprocal sum. -/
theorem on_line_through_37_div_4 {T : ℝ} (hT : T ≤ 37 / 4)
    {ρ : ℂ} (hρ : ρ ∈ cutoff T) : ρ.re = 1 / 2 := by
  obtain ⟨hz, hi, ht⟩ := mem_cutoff.mp hρ
  by_contra hne
  have hq := four_div_one_add_im_sq_le_of_off_line hz hi hne
  have hd : 0 < 1 + ρ.im ^ 2 := by positivity
  have hs := (div_le_iff₀ hd).mp hq
  have hlt := mul_lt_mul_of_pos_right reciprocalConstant_lt_231_div_5000 hd
  have h2 := pow_le_pow_left₀ hi.le (ht.trans hT) 2
  nlinarith only [hs,hlt,h2]

theorem coshMass_zero_through_37_div_4 {T : ℝ} (hT : T ≤ 37 / 4) (u : ℝ) :
    coshMass T u = 0 := by
  unfold coshMass realSum
  apply Finset.sum_eq_zero
  intro ρ hρ
  simp [coshDefect, on_line_through_37_div_4 hT hρ]

/--
info: 'RiemannResearch.Analysis.ActualZeroReciprocalConstant.on_line_through_37_div_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms on_line_through_37_div_4

end RiemannResearch.Analysis.ActualZeroReciprocalConstant
