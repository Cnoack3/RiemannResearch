/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.IntegerPrimeDirichletTail
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.ShiftedXiPrimeEvaluation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# A strictly positive signed prime test for a first ordinate below fifteen

Six even real arguments evaluate the entire completed xi derivative through
Euler's prime-power series. Combining the six values before truncation makes all
the first ten integer weights nonnegative and leaves an explicit upper for three
positive tails. All constants below are rational enclosures.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.XiFirstOrdinatePrimeTest

open IntegerPrimeDirichletTail ActualZeroReciprocalConstant ShiftedXiPrimeEvaluation RealXiPrimeCountBudget

/-- Signed coefficients of the unnormalized log derivatives at six even integers. -/
def sixLines (v : ℕ → ℝ) : ℝ :=
  (3507574070/3)*v 8 - 2754895104*v 10 + 2061390760*v 12 -
    549393284*v 16 + (395519960/3)*v 20 - (717418530/47)*v 24

/-- The equivalent integer combination of normalized xi readings. -/
def sampleTest (f : ℝ → ℝ) : ℝ :=
  8768935175*f (15/2) - 26171503488*f (19/2) + 23705993740*f (23/2) -
    8515595902*f (31/2) + 2570879740*f (39/2) - 358709265*f (47/2)

theorem sampleTest_eq_derivatives :
    sampleTest xiReading = sixLines (fun s => (logDeriv xi (s : ℂ)).re) := by
  unfold sampleTest sixLines xiReading
  norm_num
  <;> ring

theorem sampleTest_eq_primes :
    sampleTest xiReading = 21621277099891/558360 -
      (3022299136/141)*(Real.eulerMascheroniConstant+Real.log Real.pi) -
      sixLines (fun s => ∑' n : ℕ, coeff s n) := by
  rw [sampleTest_eq_derivatives]
  have h8 := logDeriv_xi_even_re 3
  have h10 := logDeriv_xi_even_re 4
  have h12 := logDeriv_xi_even_re 5
  have h16 := logDeriv_xi_even_re 7
  have h20 := logDeriv_xi_even_re 9
  have h24 := logDeriv_xi_even_re 11
  norm_num [harmonic, Finset.sum_range_succ] at h8 h10 h12 h16 h20 h24
  unfold sixLines
  linarith only [h8,h10,h12,h16,h20,h24]

theorem log_pi_upper : Real.log Real.pi ≤ 114474/100000 := by
  have he : (2718281828/1000000000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hx := Real.exp_bound (x:=(14474/100000 : ℝ)) (by norm_num) (n:=7) (by norm_num)
  norm_num [Finset.sum_range_succ] at hx
  have hl : (1155738/1000000 : ℝ) ≤ Real.exp (14474/100000) := by linarith only [(abs_le.mp hx).1]
  have hm := mul_le_mul he hl (by norm_num : 0 ≤ (1155738/1000000 : ℝ)) (Real.exp_pos _).le
  apply (Real.log_le_iff_le_exp Real.pi_pos).mpr
  rw [show (114474/100000 : ℝ) = 1+14474/100000 by norm_num, Real.exp_add]
  linarith only [Real.pi_lt_d6,hm]

private theorem log_three_upper : Real.log 3 ≤ 11/10 := by
  have he : (2718/1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h := Real.exp_bound (x:=(1/10 : ℝ)) (by norm_num) (n:=4) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  have hx : (1104/1000 : ℝ) ≤ Real.exp (1/10) := by linarith only [(abs_le.mp h).1]
  have hm := mul_le_mul he hx (by norm_num : 0 ≤ (1104/1000 : ℝ)) (Real.exp_pos _).le
  apply (Real.log_le_iff_le_exp (by norm_num : 0 < (3 : ℝ))).mpr
  rw [show (11/10 : ℝ) = 1+1/10 by norm_num, Real.exp_add]
  linarith only [hm]

def head (s : ℕ) : ℝ := ∑ n ∈ Finset.range 11, coeff s n

def headWeight (n : ℕ) : ℝ := sixLines (fun s => 1/(n : ℝ)^s)

theorem sixLines_head_eq :
    sixLines head = ∑ n ∈ Finset.range 11, (Λ n : ℝ)*headWeight n := by
  simp only [sixLines, head, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold coeff headWeight sixLines
  ring

set_option maxHeartbeats 900000 in
private theorem sixLines_head_le : sixLines head ≤ 1811141 := by
  have h2 : Real.log 2 ≤ 693148/1000000 := by linarith only [Real.log_two_lt_d9]
  have h8 : Real.log 8 = 3*Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 3 using 1 <;> norm_num
  have h16 : Real.log 16 = 4*Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 4 using 1 <;> norm_num
  have hb2 : Λ 2 ≤ 693148/1000000 := (ArithmeticFunction.vonMangoldt_le_log (n:=2)).trans (by simpa using h2)
  have hb3 : Λ 3 ≤ 11/10 := (ArithmeticFunction.vonMangoldt_le_log (n:=3)).trans (by simpa using log_three_upper)
  have hb (n : ℕ) (hn : 0 < n) (hl : n ≤ 8) : Λ n ≤ 3*(693148/1000000) := by
    have hm := Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast hl : (n : ℝ) ≤ 8)
    rw [h8] at hm
    linarith only [hm,h2,ArithmeticFunction.vonMangoldt_le_log (n:=n)]
  have h10 : Λ 10 ≤ 4*(693148/1000000) := by
    have hm := Real.log_le_log (by norm_num : 0 < (10 : ℝ)) (by norm_num : (10 : ℝ) ≤ 16)
    rw [h16] at hm
    have hl := ArithmeticFunction.vonMangoldt_le_log (n:=10)
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hm,hl,h2]
  have e4 : Λ 4 = Λ 2 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_pow (n:=2) (k:=2) (by norm_num)
  have e8 : Λ 8 = Λ 2 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_pow (n:=2) (k:=3) (by norm_num)
  have e9 : Λ 9 = Λ 3 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_pow (n:=3) (k:=2) (by norm_num)
  rw [sixLines_head_eq]
  norm_num [Finset.sum_range_succ,headWeight,sixLines,ArithmeticFunction.vonMangoldt_apply_one]
  rw [e4,e8,e9]
  linarith only [hb2,hb3,h10,hb 5 (by norm_num) (by norm_num),
    hb 6 (by norm_num) (by norm_num),hb 7 (by norm_num) (by norm_num)]

theorem lower_head {s : ℕ} (hs : 2 ≤ s) : head s ≤ ∑' n : ℕ, coeff s n :=
  (coeff_summable hs).sum_le_tsum _ (fun n _ => coeff_nonneg s n)

theorem upper_head {s : ℕ} (hs : 2 ≤ s) :
    (∑' n : ℕ, coeff s n) ≤ head s + ((1+4*(693148/1000000))/10)*(1/(11 : ℝ)^(s-2)) := by
  have h2 : Real.log 2 ≤ 693148/1000000 := by linarith only [Real.log_two_lt_d9]
  have h16 : Real.log 16 = 4*Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 4 using 1 <;> norm_num
  have h := Real.log_le_log (by norm_num : 0 < (10 : ℝ)) (by norm_num : (10 : ℝ) ≤ 16)
  rw [h16] at h
  have htail := primeSum_le_head_tail (s:=s) (X:=10) hs (by norm_num)
  change (∑' n : ℕ, coeff s n) ≤ head s + ((1+Real.log (10 : ℝ))/10)*(1/((10 : ℝ)+1)^(s-2)) at htail
  rw [show (10 : ℝ)+1=11 by norm_num] at htail
  have hco : (1 + Real.log (10 : ℝ)) / 10 ≤ (1 + 4 * (693148 / 1000000 : ℝ)) / 10 := by
    linarith only [h, h2]
  have hfactor : 0 ≤ 1 / (11 : ℝ) ^ (s - 2) := by positivity
  exact htail.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hco hfactor))

/-- Only the three positive tails move this signed combination upward. -/
theorem signed_prime_series_le : sixLines (fun s => ∑' n : ℕ, coeff s n) ≤ sixLines head + 250 := by
  have h8 := upper_head (s:=8) (by norm_num)
  have h12 := upper_head (s:=12) (by norm_num)
  have h20 := upper_head (s:=20) (by norm_num)
  norm_num at h8 h12 h20
  unfold sixLines
  linarith only [h8,h12,h20,lower_head (s:=10) (by norm_num),
    lower_head (s:=16) (by norm_num),lower_head (s:=24) (by norm_num)]

/-- The strict sign uses only exact xi normalization and certified finite prime bounds. -/
theorem six_real_line_test_positive : 1500 < sampleTest xiReading := by
  rw [sampleTest_eq_primes]
  linarith only [euler_gamma_upper, log_pi_upper, signed_prime_series_le, sixLines_head_le]

/--
info: 'RiemannResearch.Analysis.XiFirstOrdinatePrimeTest.six_real_line_test_positive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms six_real_line_test_positive

end RiemannResearch.Analysis.XiFirstOrdinatePrimeTest
