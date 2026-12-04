/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.IntegerPrimeDirichletTail
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.ShiftedXiPrimeEvaluation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# A certified σ=6 prime-power estimate through height fifteen

Use the first eight integer Dirichlet terms and a 9⁻⁴ bound against the σ=2
tail. The two-line weight is at least 30/((1+γ²)(36+γ²)). Counting both signs
gives a strict unconditional upper on the number of positive-height copies.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.XiSixPrimeBudget

open ActualZeroOrdinate IntegerPrimeDirichletTail ActualZeroReciprocalConstant
open RealXiPrimeCountBudget ShiftedXiPrimeEvaluation

private theorem log_three_le : Real.log 3 ≤ 11/10 := by
  have he : (2718/1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := Real.exp_bound (x:=(1/10 : ℝ)) (by norm_num) (n:=4) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  have hx : (1104/1000 : ℝ) ≤ Real.exp (1/10) := by linarith only [(abs_le.mp h).1]
  have hmul := mul_le_mul he hx (by norm_num : 0 ≤ (1104/1000 : ℝ)) (Real.exp_pos _).le
  apply (Real.log_le_iff_le_exp (by norm_num : 0 < (3 : ℝ))).2
  rw [show (11/10 : ℝ)=1+1/10 by norm_num, Real.exp_add]
  linarith only [hmul]

theorem primeSix_le : (∑' n : ℕ, coeff 6 n) ≤ 12772 / 1000000 := by
  have h2 : Real.log 2 ≤ 693148/1000000 := by linarith only [Real.log_two_lt_d9]
  have h8 : Real.log 8 = 3*Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 3 using 1 <;> norm_num
  have hΛ2 : Λ 2 ≤ 693148/1000000 :=
    (ArithmeticFunction.vonMangoldt_le_log (n:=2)).trans (by simpa using h2)
  have hΛ3 : Λ 3 ≤ 11/10 :=
    (ArithmeticFunction.vonMangoldt_le_log (n:=3)).trans (by simpa using log_three_le)
  have e4 : Λ 4 = Λ 2 := by
    simpa using (ArithmeticFunction.vonMangoldt_apply_pow (n:=2) (k:=2) (by norm_num))
  have hΛ (k : ℕ) (hk : 0 < k) (hle : k ≤ 8) : Λ k ≤ 3 * (693148/1000000) := by
    have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have he := Real.log_le_log hp (by exact_mod_cast hle : (k : ℝ) ≤ 8)
    rw [h8] at he
    linarith only [ArithmeticFunction.vonMangoldt_le_log (n:=k), he, h2]
  have head : (∑ n ∈ Finset.range 9, coeff 6 n) ≤ 12713/1000000 := by
    norm_num [Finset.sum_range_succ, coeff, ArithmeticFunction.vonMangoldt_apply_one]
    rw [e4]
    linarith only [hΛ2,hΛ3,hΛ 5 (by norm_num) (by norm_num),hΛ 6 (by norm_num) (by norm_num),
      hΛ 7 (by norm_num) (by norm_num),hΛ 8 (by norm_num) (by norm_num)]
  have ht := primeSum_le_head_tail (s:=6) (X:=8) (by norm_num) (by norm_num)
  norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] at ht
  rw [h8] at ht
  norm_num at ht
  linarith only [head,ht,h2]

theorem readings_one_six_lt : xiReading (1/2) - xiReading (11/2) < 2033/1000000 := by
  have h₁ : xiReading (1/2) = reciprocalConstant := by
    unfold xiReading
    rw [show (1/2 : ℝ)+1/2=1 by norm_num, Complex.ofReal_one, logDeriv_xi_one_eq_constant]
    norm_num [Complex.div_re] <;> ring
  have hd := logDeriv_xi_even_re 2
  norm_num [harmonic, Finset.sum_range_succ] at hd
  have hl : Real.log (4*Real.pi) = 2*Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [h₁, xiReading, show (11/2 : ℝ)+1/2=6 by norm_num, reciprocalConstant, hl]
  norm_num only [Complex.ofReal_ofNat]
  linarith only [hd,primeSix_le,Real.log_two_gt_d9,euler_gamma_upper,log_pi_lower]

theorem six_line_count_lt {T H : ℝ} (hT : T ≤ H) (hH : 0 ≤ H) :
    (Zeta23.Ncount 0 T : ℝ) < (2033/60000000 : ℝ)*((H^2+1)*(H^2+36)) := by
  have h := positive_count_budget (q:=1/2) (r:=11/2) (by norm_num) (by norm_num) hT hH
  norm_num only at h
  have hd : 0 < (H^2+1)*(H^2+36) := by positivity
  have h' : (2*(Zeta23.Ncount 0 T : ℝ)*30)/((H^2+1)*(H^2+36)) ≤
      xiReading (1/2) - xiReading (11/2) := by simpa only [mul_div_assoc] using h
  have he := (div_le_iff₀ hd).mp h'
  have hu := mul_lt_mul_of_pos_right readings_one_six_lt hd
  linarith only [he,hu]

theorem count_zero_through_62_div_5 {T : ℝ} (hT : T ≤ 62/5) : Zeta23.Ncount 0 T = 0 := by
  have h := six_line_count_lt hT (by norm_num)
  by_contra hn
  have hp : (1 : ℝ) ≤ (Zeta23.Ncount 0 T : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  norm_num at h
  linarith

theorem cutoff_empty_through_62_div_5 {T : ℝ} (hT : T ≤ 62 / 5) : cutoff T = ∅ :=
  cutoff_empty_of_count_zero (count_zero_through_62_div_5 hT)

/-- An empty positive cutoff excludes both ordinate signs for every actual nontrivial zero. -/
theorem abs_im_gt_of_cutoff_empty {H : ℝ} (hH : cutoff H = ∅)
    (ρ : ActualZeroHorizontalEnergy.ActualZero) : H < |(ρ : ℂ).im| := by
  have hnot (z : ActualZeroHorizontalEnergy.ActualZero) (hp : 0 < (z : ℂ).im)
      (hle : (z : ℂ).im ≤ H) : False := by
    have hz : (z : ℂ) ∈ cutoff H := mem_cutoff.mpr ⟨z.property, hp, hle⟩
    rw [hH] at hz
    simpa using hz
  by_contra! hle
  rcases lt_trichotomy (ρ : ℂ).im 0 with hneg | hzero | hpos
  · let z := oneSubEquiv ρ
    have he : (z : ℂ).im = -(ρ : ℂ).im := by
      change (1 - (ρ : ℂ)).im = _
      simp
    rw [abs_of_neg hneg] at hle
    exact hnot z (by rw [he]; linarith) (he.trans_le hle)
  · have h := twenty_lt_ordinate_sq ρ
    rw [hzero] at h
    norm_num at h
  · rw [abs_of_pos hpos] at hle
    exact hnot ρ hpos hle

/-- The certified empty positive cutoff puts every signed ordinate above the same absolute height. -/
theorem abs_im_gt_62_div_5 (ρ : ActualZeroHorizontalEnergy.ActualZero) :
    (62 / 5 : ℝ) < |(ρ : ℂ).im| :=
  abs_im_gt_of_cutoff_empty (cutoff_empty_through_62_div_5 le_rfl) ρ

theorem count_le_one_through_fifteen {T : ℝ} (hT : T ≤ 15) : Zeta23.Ncount 0 T ≤ 1 := by
  have h := six_line_count_lt hT (by norm_num)
  by_contra! hn
  have h₂ : 2 ≤ Zeta23.Ncount 0 T := by omega
  have h₂' : (2 : ℝ) ≤ (Zeta23.Ncount 0 T : ℝ) := by exact_mod_cast h₂
  norm_num at h
  linarith

/-- Unconditional critical-line location and analytic simplicity through height 15. -/
theorem simple_on_line_through_fifteen {T : ℝ} (hT : T ≤ 15) {ρ : ℂ} (hρ : ρ ∈ cutoff T) :
    zeroMult ρ = 1 ∧ ρ.re = 1/2 :=
  simple_on_line_of_count_le_one (count_le_one_through_fifteen hT) hρ

/-- Critical-line location and analytic simplicity through fifteen for either ordinate sign. -/
theorem simple_on_line_of_abs_im_le_fifteen (ρ : ActualZeroHorizontalEnergy.ActualZero)
    (h : |(ρ : ℂ).im| ≤ 15) : zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 := by
  rcases lt_trichotomy (ρ : ℂ).im 0 with hneg | hzero | hpos
  · let z := oneSubEquiv ρ
    have e : (z : ℂ) = 1 - (ρ : ℂ) := rfl
    have he : (z : ℂ).im = -(ρ : ℂ).im := by simp [e]
    rw [abs_of_neg hneg] at h
    have hz : (z : ℂ) ∈ cutoff 15 :=
      mem_cutoff.mpr ⟨z.property, by rw [he]; linarith, he.trans_le h⟩
    obtain ⟨hm, hre⟩ := simple_on_line_through_fifteen (T := 15) le_rfl hz
    refine ⟨?_, ?_⟩
    · simpa only [z, oneSub_mult] using hm
    · rw [e, Complex.sub_re, Complex.one_re] at hre
      linarith
  · have h' := twenty_lt_ordinate_sq ρ
    rw [hzero] at h'
    norm_num at h'
  · rw [abs_of_pos hpos] at h
    exact simple_on_line_through_fifteen (T := 15) le_rfl (mem_cutoff.mpr ⟨ρ.property, hpos, h⟩)

/--
info: 'RiemannResearch.Analysis.XiSixPrimeBudget.simple_on_line_through_fifteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_on_line_through_fifteen

end RiemannResearch.Analysis.XiSixPrimeBudget
