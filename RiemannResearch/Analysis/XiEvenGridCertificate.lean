/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.XiEvenGridLayers
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.XiFirstOrdinatePrimeTest
import RiemannResearch.Analysis.XiPrimeDividedDifferences
import RiemannResearch.Analysis.IntegerPrimeDirichletTail
import RiemannResearch.Analysis.ShiftedXiPrimeEvaluation
import RiemannResearch.RH.DigammaAsymptotic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Prime-side enclosures of three signed xi divided differences

At σ = 12, 14, …, 28 the finite head contains the prime powers 2, 3, 4.
For the upper bound isolate 5 and compare the remaining tail with the σ = 2 tail.
The archimedean constant is shared across the readings, so it is retained
in the signed combination. The grid starting at 16 also gives a separate
four-line upper bound for counting additional occurrences.

For related use of logarithmic derivatives and explicit truncation errors
in finite-window verification, see Hiary, Ireland and Kyi, arXiv:2408.00187,
§§4–5. The rational grids and error estimates below are evaluated here.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.XiEvenGridCertificate

open ActualZeroReciprocalConstant InterlacedXiKernels RealXiPrimeCountBudget
open IntegerPrimeDirichletTail ShiftedXiPrimeEvaluation XiFirstOrdinatePrimeTest

/-- The exact von Mangoldt head at 2, 3 and 4, with the two logarithms as parameters. -/
private def primeHead (s : ℕ) (a b : ℝ) : ℝ :=
  a / (2 : ℝ)^s + b / (3 : ℝ)^s + a / (4 : ℝ)^s

private theorem primeHead_mono (s : ℕ) {a b c d : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    primeHead s a b ≤ primeHead s c d := by
  unfold primeHead
  gcongr

private def lowerHead (s : ℕ) : ℝ := primeHead s (693147180 / 10^9) (10986 / 10000)

private def upperSum (s : ℕ) : ℝ :=
  primeHead s (693147181 / 10^9) (109862 / 100000) +
    2 / (5 : ℝ)^s + (3 / 5) * (1 / (6 : ℝ)^(s-2))

private theorem primeSum_bounds {s : ℕ} (hs : 2 ≤ s) :
    lowerHead s ≤ ∑' n : ℕ, coeff s n ∧ (∑' n : ℕ, coeff s n) ≤ upperSum s := by
  have h₂ := ArithmeticFunction.vonMangoldt_apply_prime (p := 2) (by decide)
  have h₃ := ArithmeticFunction.vonMangoldt_apply_prime (p := 3) (by decide)
  have h₄ : Λ 4 = Real.log 2 := by
    calc
      Λ 4 = Λ 2 := by
        simpa using ArithmeticFunction.vonMangoldt_apply_pow (n := 2) (k := 2) (by decide)
      _ = _ := by simpa using h₂
  have hhead : (∑ n ∈ Finset.range 5, coeff s n) = primeHead s (Real.log 2) (Real.log 3) := by
    simp [Finset.sum_range_succ, coeff, primeHead, h₂, h₃, h₄,
      ArithmeticFunction.vonMangoldt_apply_one]
  have hlog : Real.log 5 ≤ 2 := by
    have hl : Real.log 5 ≤ Real.log (2 * 3) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)] at hl
    linarith only [hl, Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hupper : Real.log 2 ≤ 693147181 / 10^9 := by linarith only [Real.log_two_lt_d9]
  constructor
  · have hh := (coeff_summable hs).sum_le_tsum (Finset.range 5) (fun n _ => coeff_nonneg s n)
    rw [hhead] at hh
    exact (primeHead_mono s (by linarith only [Real.log_two_gt_d9])
      (by linarith only [Real.log_three_gt_d9])).trans hh
  · have h₅ := ArithmeticFunction.vonMangoldt_apply_prime (p := 5) (by decide)
    have head5 : (∑ n ∈ Finset.range 6, coeff s n) =
        primeHead s (Real.log 2) (Real.log 3) + Real.log 5 / (5 : ℝ)^s := by
      rw [show (6 : ℕ) = 5 + 1 by decide, Finset.sum_range_succ, hhead]
      simp [coeff, h₅]
    have ht := primeSum_le_head_tail (s := s) (X := 5) hs (by norm_num)
    change (∑' n : ℕ, coeff s n) ≤ (∑ n ∈ Finset.range 6, coeff s n) +
      ((1 + Real.log 5) / 5) * (1 / ((5 : ℝ)+1)^(s-2)) at ht
    rw [head5, show (5 : ℝ)+1 = 6 by norm_num] at ht
    apply ht.trans
    unfold upperSum
    apply add_le_add
    · apply add_le_add (primeHead_mono s hupper (by linarith only [Real.log_three_lt_d9]))
      exact div_le_div_of_nonneg_right hlog (by positivity)
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [hlog]

private theorem gamma_lower : (577215 / 10^6 : ℝ) < Real.eulerMascheroniConstant := by
  have h := (RiemannResearch.RH.DigammaAsymptotic.harmonic_bernoulli_bounds 16 (by norm_num)).2
  have hl : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 4 using 1 <;> norm_num
  norm_num [harmonic, Finset.sum_range_succ] at h
  rw [hl] at h
  linarith only [h, Real.log_two_lt_d9]

private def arch (k : ℕ) : ℝ :=
  1 / ((2 * (k+1) : ℕ) : ℝ) + 1 / (((2 * (k+1) : ℕ) : ℝ) - 1) + ((harmonic k : ℚ) : ℝ)/2

/-- Enclose each reading while keeping the common gamma and log-pi term exact. -/
private theorem even_log_bounds (k : ℕ) :
    arch k - upperSum (2*(k+1)) ≤
      (logDeriv xi ((2*(k+1) : ℕ) : ℂ)).re + (Real.eulerMascheroniConstant + Real.log Real.pi)/2 ∧
    (logDeriv xi ((2*(k+1) : ℕ) : ℂ)).re + (Real.eulerMascheroniConstant + Real.log Real.pi)/2 ≤
      arch k - lowerHead (2*(k+1)) := by
  have h := primeSum_bounds (s := 2*(k+1)) (by omega)
  rw [logDeriv_xi_even_re k]
  unfold arch
  constructor <;> linarith only [h.1, h.2]

set_option maxHeartbeats 6000000 in
/-- Rational bounds for the nine-node reading and its first eight nodes,
and for the order-three reading at 16, 18, 20 and 22. -/
theorem even_grid_reading_bounds :
    evenDifference 12 8 < 3152 / 10^28 ∧
    evenDifference 12 7 < (24229 / 25) * evenDifference 12 8 ∧
    evenDifference 16 3 < 32728 / 10^15 := by
  have h12 := even_log_bounds 5
  have h14 := even_log_bounds 6
  have h16 := even_log_bounds 7
  have h18 := even_log_bounds 8
  have h20 := even_log_bounds 9
  have h22 := even_log_bounds 10
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic, Finset.sum_range_succ] at h12 h14 h16 h18 h20 h22 h24 h26 h28
  refine ⟨?_, ?_, ?_⟩
  · norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
    linarith only [h12.2, h14.1, h16.2, h18.1, h20.2, h22.1, h24.2, h26.1, h28.2,
      gamma_lower, euler_gamma_upper, log_pi_lower, log_pi_upper]
  · norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
    linarith only [h12.1, h14.2, h16.1, h18.2, h20.1, h22.2, h24.1, h26.2, h28.1,
      gamma_lower, euler_gamma_upper, log_pi_lower, log_pi_upper]
  · norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
    linarith only [h16.2, h18.1, h20.2, h22.1,
      gamma_lower, euler_gamma_upper, log_pi_lower, log_pi_upper]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
/-- The last of thirteen even nodes improves the first-ordinate ratio. -/
theorem thirteen_node_ratio :
    evenDifference 12 11 < (916381 / 625) * evenDifference 12 12 := by
  have h12 := even_log_bounds 5
  have h14 := even_log_bounds 6
  have h16 := even_log_bounds 7
  have h18 := even_log_bounds 8
  have h20 := even_log_bounds 9
  have h22 := even_log_bounds 10
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic, Finset.sum_range_succ] at h12 h14 h16 h18 h20 h22 h24 h26 h28 h30 h32 h34 h36
  norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
  linarith only [h12.1, h14.2, h16.1, h18.2, h20.1, h22.2, h24.1, h26.2, h28.1, h30.2, h32.1, h34.2, h36.1,
    gamma_lower, euler_gamma_upper, log_pi_lower, log_pi_upper]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
/-- The seven-node reading pays for the first zero and the residual count. -/
theorem seven_node_count_bound :
    evenDifference 22 6 < 3815 / 10^24 := by
  have h22 := even_log_bounds 10
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic, Finset.sum_range_succ] at h22 h24 h26 h28 h30 h32 h34
  norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
  linarith only [h22.2, h24.1, h26.2, h28.1, h30.2, h32.1, h34.2,
    gamma_lower, euler_gamma_upper, log_pi_lower, log_pi_upper]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
/-- The eight-node reading pays for the first zero and the residual count. -/
theorem eight_node_count_bound :
    evenDifference 22 7 < 2501 / 10^27 := by
  have h22 := even_log_bounds 10
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic, Finset.sum_range_succ] at h22 h24 h26 h28 h30 h32 h34 h36
  norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
  linarith only [h22.2, h24.1, h26.2, h28.1, h30.2, h32.1, h34.2, h36.1,
    gamma_lower, euler_gamma_upper, log_pi_lower, log_pi_upper]

-- Normalize eleven harmonic sums and the signed rational divided difference.
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
/-- Use the eleven even abscissae from 26 to 46 to count occurrences. -/
theorem eleven_node_count_bound :
    evenDifference 26 10 < 479 / 10^37 := by
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h26 h28 h30 h32 h34 h36 h38 h40 h42 h44 h46
  norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
  linarith only [h26.2, h28.1, h30.2, h32.1, h34.2, h36.1, h38.2, h40.1, h42.2, h44.1, h46.2,
    gamma_lower, euler_gamma_upper, log_pi_lower, log_pi_upper]

#print axioms eleven_node_count_bound

-- The fifteen harmonic sums and their signed weights require exact rational normalization.
set_option maxHeartbeats 65000000 in
set_option maxRecDepth 8192 in
/-- The signed difference at the even arguments 32 through 60 bounds the count. -/
theorem fifteen_node_count_bound :
    evenDifference 32 14 < 1757 / 10^53 := by
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  have h48 := even_log_bounds 23
  have h50 := even_log_bounds 24
  have h52 := even_log_bounds 25
  have h54 := even_log_bounds 26
  have h56 := even_log_bounds 27
  have h58 := even_log_bounds 28
  have h60 := even_log_bounds 29
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h32 h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58 h60
  norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
  linarith only [h32.2, h34.1, h36.2, h38.1, h40.2, h42.1, h44.2, h46.1,
    h48.2, h50.1, h52.2, h54.1, h56.2, h58.1, h60.2,
    gamma_lower, euler_gamma_upper, log_pi_lower, log_pi_upper]

#print axioms fifteen_node_count_bound

private theorem gamma_upper_six : Real.eulerMascheroniConstant < 577216 / 10^6 := by
  have h := (RiemannResearch.RH.DigammaAsymptotic.harmonic_bernoulli_bounds 16 (by norm_num)).1
  have hl : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 4 using 1 <;> norm_num
  norm_num [harmonic, Finset.sum_range_succ] at h
  rw [hl] at h
  linarith only [h, Real.log_two_gt_d9]

-- Normalize the signed combination before applying the thirteen endpoint bounds.
set_option maxHeartbeats 35000000 in
set_option maxRecDepth 8192 in
/-- Subtracting the last-node multiple reverses the alternating signs.
The coefficient of the shared archimedean constant is positive. -/
theorem thirteen_signed_residual :
    evenDifference 12 11 - (36519881249 / 25000000) * evenDifference 12 12 <
      64 / 10^38 := by
  have h12 := even_log_bounds 5
  have h14 := even_log_bounds 6
  have h16 := even_log_bounds 7
  have h18 := even_log_bounds 8
  have h20 := even_log_bounds 9
  have h22 := even_log_bounds 10
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h12 h14 h16 h18 h20 h22 h24 h26 h28 h30 h32 h34 h36
  norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
  linarith only [h12.1, h14.2, h16.1, h18.2, h20.1, h22.2, h24.1, h26.2,
    h28.1, h30.2, h32.1, h34.2, h36.1,
    gamma_upper_six, log_pi_upper]

#print axioms thirteen_signed_residual

-- Normalize the signed combination before applying the thirteen endpoint bounds.
set_option maxHeartbeats 35000000 in
set_option maxRecDepth 8192 in
/-- Subtracting the last-node multiple reverses the alternating signs.
The coefficient of the shared archimedean constant is positive. -/
theorem shifted_signed_residual :
    evenDifference 18 11 - (120143921 / 62500) * evenDifference 18 12 <
      225 / 10^40 := by
  have h18 := even_log_bounds 8
  have h20 := even_log_bounds 9
  have h22 := even_log_bounds 10
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h18 h20 h22 h24 h26 h28 h30 h32 h34 h36 h38 h40 h42
  norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
  linarith only [h18.1, h20.2, h22.1, h24.2, h26.1, h28.2, h30.1, h32.2,
    h34.1, h36.2, h38.1, h40.2, h42.1,
    gamma_upper_six, log_pi_upper]

#print axioms shifted_signed_residual

-- Normalize the two differences together before using the logarithmic bounds.
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
/-- The grid runs from 22 through 50. The multiplier is (50 − 1/2)² + (14127/1000)²,
so the shared constant has positive coefficient after the subtraction. -/
theorem fifteen_signed_residual :
    evenDifference 22 13 - (2649822129 / 1000000) * evenDifference 22 14 <
      322 / 10^48 := by
  have h22 := even_log_bounds 10
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  have h48 := even_log_bounds 23
  have h50 := even_log_bounds 24
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h22 h24 h26 h28 h30 h32 h34 h36 h38 h40 h42 h44 h46 h48 h50
  norm_num [evenDifference, dividedDifference, evenGrid, xiReading]
  linarith only [h22.1, h24.2, h26.1, h28.2, h30.1, h32.2, h34.1, h36.2,
    h38.1, h40.2, h42.1, h44.2, h46.1, h48.2, h50.1,
    gamma_upper_six, log_pi_upper]

#print axioms fifteen_signed_residual

-- Reduce the exact rational coefficients jointly before linear elimination.
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
/-- The multiplier is (58 − 1/2)² + (141287/10000)². The coefficient of the
shared archimedean constant is positive after subtraction. -/
theorem eighteen_signed_residual :
    evenDifference 24 16 - (350587016369 / 100000000) * evenDifference 24 17 <
      2122 / 10^60 := by
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  have h48 := even_log_bounds 23
  have h50 := even_log_bounds 24
  have h52 := even_log_bounds 25
  have h54 := even_log_bounds 26
  have h56 := even_log_bounds 27
  have h58 := even_log_bounds 28
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h24 h26 h28 h30 h32 h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58
  have e6_24 := evenDifference_layer 24 0 6
  have e6_26 := evenDifference_layer 26 0 6
  have e6_28 := evenDifference_layer 28 0 6
  have e6_30 := evenDifference_layer 30 0 6
  have e6_32 := evenDifference_layer 32 0 6
  have e6_34 := evenDifference_layer 34 0 6
  have e6_36 := evenDifference_layer 36 0 6
  have e6_38 := evenDifference_layer 38 0 6
  have e6_40 := evenDifference_layer 40 0 6
  have e6_42 := evenDifference_layer 42 0 6
  have e6_44 := evenDifference_layer 44 0 6
  have e6_46 := evenDifference_layer 46 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_24 e6_26 e6_28 e6_30 e6_32 e6_34 e6_36 e6_38 e6_40 e6_42 e6_44 e6_46
  have e12_24 := evenDifference_layer 24 6 6
  have e12_26 := evenDifference_layer 26 6 6
  have e12_28 := evenDifference_layer 28 6 6
  have e12_30 := evenDifference_layer 30 6 6
  have e12_32 := evenDifference_layer 32 6 6
  have e12_34 := evenDifference_layer 34 6 6
  norm_num [evenLayer, evenGrid] at e12_24 e12_26 e12_28 e12_30 e12_32 e12_34
  have e16_24 := evenDifference_layer 24 12 4
  norm_num [evenLayer, evenGrid] at e16_24
  have e17_24 := evenDifference_layer 24 12 5
  norm_num [evenLayer, evenGrid] at e17_24
  linarith only [e6_24,e6_26,e6_28,e6_30,e6_32,e6_34,e6_36,e6_38,
    e6_40,e6_42,e6_44,e6_46,e12_24,e12_26,e12_28,e12_30,
    e12_32,e12_34,e16_24,e17_24,
    h24.1, h26.2, h28.1, h30.2, h32.1, h34.2, h36.1, h38.2,
    h40.1, h42.2, h44.1, h46.2, h48.1, h50.2, h52.1, h54.2,
    h56.1, h58.2,
    gamma_upper_six, log_pi_upper]

#print axioms eighteen_signed_residual

-- Reduce the exact rational coefficients jointly before linear elimination.
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 16384 in
/-- A counting bound on the nineteen even abscissae 32 through 68. -/
theorem nineteen_node_count_bound :
    evenDifference 32 18 < 46262 / 10^69 := by
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  have h48 := even_log_bounds 23
  have h50 := even_log_bounds 24
  have h52 := even_log_bounds 25
  have h54 := even_log_bounds 26
  have h56 := even_log_bounds 27
  have h58 := even_log_bounds 28
  have h60 := even_log_bounds 29
  have h62 := even_log_bounds 30
  have h64 := even_log_bounds 31
  have h66 := even_log_bounds 32
  have h68 := even_log_bounds 33
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h32 h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58 h60 h62 h64 h66 h68
  have e6_32 := evenDifference_layer 32 0 6
  have e6_34 := evenDifference_layer 34 0 6
  have e6_36 := evenDifference_layer 36 0 6
  have e6_38 := evenDifference_layer 38 0 6
  have e6_40 := evenDifference_layer 40 0 6
  have e6_42 := evenDifference_layer 42 0 6
  have e6_44 := evenDifference_layer 44 0 6
  have e6_46 := evenDifference_layer 46 0 6
  have e6_48 := evenDifference_layer 48 0 6
  have e6_50 := evenDifference_layer 50 0 6
  have e6_52 := evenDifference_layer 52 0 6
  have e6_54 := evenDifference_layer 54 0 6
  have e6_56 := evenDifference_layer 56 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_32 e6_34 e6_36 e6_38 e6_40 e6_42 e6_44 e6_46 e6_48 e6_50 e6_52 e6_54 e6_56
  have e12_32 := evenDifference_layer 32 6 6
  have e12_34 := evenDifference_layer 34 6 6
  have e12_36 := evenDifference_layer 36 6 6
  have e12_38 := evenDifference_layer 38 6 6
  have e12_40 := evenDifference_layer 40 6 6
  have e12_42 := evenDifference_layer 42 6 6
  have e12_44 := evenDifference_layer 44 6 6
  norm_num [evenLayer, evenGrid] at e12_32 e12_34 e12_36 e12_38 e12_40 e12_42 e12_44
  have e18_32 := evenDifference_layer 32 12 6
  norm_num [evenLayer, evenGrid] at e18_32
  linarith only [e6_32,e6_34,e6_36,e6_38,e6_40,e6_42,e6_44,e6_46,
    e6_48,e6_50,e6_52,e6_54,e6_56,e12_32,e12_34,e12_36,
    e12_38,e12_40,e12_42,e12_44,e18_32,
    h32.2, h34.1, h36.2, h38.1, h40.2, h42.1, h44.2, h46.1,
    h48.2, h50.1, h52.2, h54.1, h56.2, h58.1, h60.2, h62.1,
    h64.2, h66.1, h68.2,
    gamma_lower, log_pi_lower]

#print axioms nineteen_node_count_bound

-- Keep each exact expansion to at most six orders.
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
/-- Signed estimate on 28 through 70 with the shared constant retained. -/
theorem twentytwo_signed_residual :
    evenDifference 28 20 - (502955945329 / 100000000) * evenDifference 28 21 <
      25522 / 10^77 := by
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  have h48 := even_log_bounds 23
  have h50 := even_log_bounds 24
  have h52 := even_log_bounds 25
  have h54 := even_log_bounds 26
  have h56 := even_log_bounds 27
  have h58 := even_log_bounds 28
  have h60 := even_log_bounds 29
  have h62 := even_log_bounds 30
  have h64 := even_log_bounds 31
  have h66 := even_log_bounds 32
  have h68 := even_log_bounds 33
  have h70 := even_log_bounds 34
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h28 h30 h32 h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58 h60 h62 h64 h66 h68 h70
  have e6_28 := evenDifference_layer 28 0 6
  have e6_30 := evenDifference_layer 30 0 6
  have e6_32 := evenDifference_layer 32 0 6
  have e6_34 := evenDifference_layer 34 0 6
  have e6_36 := evenDifference_layer 36 0 6
  have e6_38 := evenDifference_layer 38 0 6
  have e6_40 := evenDifference_layer 40 0 6
  have e6_42 := evenDifference_layer 42 0 6
  have e6_44 := evenDifference_layer 44 0 6
  have e6_46 := evenDifference_layer 46 0 6
  have e6_48 := evenDifference_layer 48 0 6
  have e6_50 := evenDifference_layer 50 0 6
  have e6_52 := evenDifference_layer 52 0 6
  have e6_54 := evenDifference_layer 54 0 6
  have e6_56 := evenDifference_layer 56 0 6
  have e6_58 := evenDifference_layer 58 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_28 e6_30 e6_32 e6_34 e6_36 e6_38 e6_40 e6_42 e6_44 e6_46 e6_48 e6_50 e6_52 e6_54 e6_56 e6_58
  have e12_28 := evenDifference_layer 28 6 6
  have e12_30 := evenDifference_layer 30 6 6
  have e12_32 := evenDifference_layer 32 6 6
  have e12_34 := evenDifference_layer 34 6 6
  have e12_36 := evenDifference_layer 36 6 6
  have e12_38 := evenDifference_layer 38 6 6
  have e12_40 := evenDifference_layer 40 6 6
  have e12_42 := evenDifference_layer 42 6 6
  have e12_44 := evenDifference_layer 44 6 6
  have e12_46 := evenDifference_layer 46 6 6
  norm_num [evenLayer, evenGrid] at e12_28 e12_30 e12_32 e12_34 e12_36 e12_38 e12_40 e12_42 e12_44 e12_46
  have e18_28 := evenDifference_layer 28 12 6
  have e18_30 := evenDifference_layer 30 12 6
  have e18_32 := evenDifference_layer 32 12 6
  have e18_34 := evenDifference_layer 34 12 6
  norm_num [evenLayer, evenGrid] at e18_28 e18_30 e18_32 e18_34
  have e20_28 := evenDifference_layer 28 18 2
  norm_num [evenLayer, evenGrid] at e20_28
  have e21_28 := evenDifference_layer 28 18 3
  norm_num [evenLayer, evenGrid] at e21_28
  linarith only [e6_28, e6_30, e6_32, e6_34, e6_36, e6_38, e6_40, e6_42,
    e6_44, e6_46, e6_48, e6_50, e6_52, e6_54, e6_56, e6_58,
    e12_28, e12_30, e12_32, e12_34, e12_36, e12_38, e12_40, e12_42,
    e12_44, e12_46, e18_28, e18_30, e18_32, e18_34, e20_28, e21_28,
    h28.1, h30.2, h32.1, h34.2, h36.1, h38.2, h40.1, h42.2,
    h44.1, h46.2, h48.1, h50.2, h52.1, h54.2, h56.1, h58.2,
    h60.1, h62.2, h64.1, h66.2, h68.1, h70.2, gamma_upper_six, log_pi_upper]

#print axioms twentytwo_signed_residual

-- Keep each exact expansion to at most six orders.
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
/-- Independent counting estimate on 32 through 72. -/
theorem twentyone_node_count_bound :
    evenDifference 32 20 < 16995 / 10^76 := by
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  have h48 := even_log_bounds 23
  have h50 := even_log_bounds 24
  have h52 := even_log_bounds 25
  have h54 := even_log_bounds 26
  have h56 := even_log_bounds 27
  have h58 := even_log_bounds 28
  have h60 := even_log_bounds 29
  have h62 := even_log_bounds 30
  have h64 := even_log_bounds 31
  have h66 := even_log_bounds 32
  have h68 := even_log_bounds 33
  have h70 := even_log_bounds 34
  have h72 := even_log_bounds 35
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h32 h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58 h60 h62 h64 h66 h68 h70 h72
  have e6_32 := evenDifference_layer 32 0 6
  have e6_34 := evenDifference_layer 34 0 6
  have e6_36 := evenDifference_layer 36 0 6
  have e6_38 := evenDifference_layer 38 0 6
  have e6_40 := evenDifference_layer 40 0 6
  have e6_42 := evenDifference_layer 42 0 6
  have e6_44 := evenDifference_layer 44 0 6
  have e6_46 := evenDifference_layer 46 0 6
  have e6_48 := evenDifference_layer 48 0 6
  have e6_50 := evenDifference_layer 50 0 6
  have e6_52 := evenDifference_layer 52 0 6
  have e6_54 := evenDifference_layer 54 0 6
  have e6_56 := evenDifference_layer 56 0 6
  have e6_58 := evenDifference_layer 58 0 6
  have e6_60 := evenDifference_layer 60 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_32 e6_34 e6_36 e6_38 e6_40 e6_42 e6_44 e6_46 e6_48 e6_50 e6_52 e6_54 e6_56 e6_58 e6_60
  have e12_32 := evenDifference_layer 32 6 6
  have e12_34 := evenDifference_layer 34 6 6
  have e12_36 := evenDifference_layer 36 6 6
  have e12_38 := evenDifference_layer 38 6 6
  have e12_40 := evenDifference_layer 40 6 6
  have e12_42 := evenDifference_layer 42 6 6
  have e12_44 := evenDifference_layer 44 6 6
  have e12_46 := evenDifference_layer 46 6 6
  have e12_48 := evenDifference_layer 48 6 6
  norm_num [evenLayer, evenGrid] at e12_32 e12_34 e12_36 e12_38 e12_40 e12_42 e12_44 e12_46 e12_48
  have e18_32 := evenDifference_layer 32 12 6
  have e18_34 := evenDifference_layer 34 12 6
  have e18_36 := evenDifference_layer 36 12 6
  norm_num [evenLayer, evenGrid] at e18_32 e18_34 e18_36
  have e20_32 := evenDifference_layer 32 18 2
  norm_num [evenLayer, evenGrid] at e20_32
  linarith only [e6_32, e6_34, e6_36, e6_38, e6_40, e6_42, e6_44, e6_46,
    e6_48, e6_50, e6_52, e6_54, e6_56, e6_58, e6_60, e12_32,
    e12_34, e12_36, e12_38, e12_40, e12_42, e12_44, e12_46, e12_48,
    e18_32, e18_34, e18_36, e20_32, h32.2, h34.1, h36.2, h38.1,
    h40.2, h42.1, h44.2, h46.1, h48.2, h50.1, h52.2, h54.1,
    h56.2, h58.1, h60.2, h62.1, h64.2, h66.1, h68.2, h70.1,
    h72.2, gamma_lower, log_pi_lower]

#print axioms twentyone_node_count_bound

-- Keep each exact expansion to at most six orders.
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
/-- Signed estimate on 28 through 74 with the shared constant retained. -/
theorem twentyfour_signed_residual :
    evenDifference 28 22 - (560163287209 / 100000000) * evenDifference 28 23 <
      7657 / 10^84 := by
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  have h48 := even_log_bounds 23
  have h50 := even_log_bounds 24
  have h52 := even_log_bounds 25
  have h54 := even_log_bounds 26
  have h56 := even_log_bounds 27
  have h58 := even_log_bounds 28
  have h60 := even_log_bounds 29
  have h62 := even_log_bounds 30
  have h64 := even_log_bounds 31
  have h66 := even_log_bounds 32
  have h68 := even_log_bounds 33
  have h70 := even_log_bounds 34
  have h72 := even_log_bounds 35
  have h74 := even_log_bounds 36
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h28 h30 h32 h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58 h60 h62 h64 h66 h68 h70 h72 h74
  have e6_28 := evenDifference_layer 28 0 6
  have e6_30 := evenDifference_layer 30 0 6
  have e6_32 := evenDifference_layer 32 0 6
  have e6_34 := evenDifference_layer 34 0 6
  have e6_36 := evenDifference_layer 36 0 6
  have e6_38 := evenDifference_layer 38 0 6
  have e6_40 := evenDifference_layer 40 0 6
  have e6_42 := evenDifference_layer 42 0 6
  have e6_44 := evenDifference_layer 44 0 6
  have e6_46 := evenDifference_layer 46 0 6
  have e6_48 := evenDifference_layer 48 0 6
  have e6_50 := evenDifference_layer 50 0 6
  have e6_52 := evenDifference_layer 52 0 6
  have e6_54 := evenDifference_layer 54 0 6
  have e6_56 := evenDifference_layer 56 0 6
  have e6_58 := evenDifference_layer 58 0 6
  have e6_60 := evenDifference_layer 60 0 6
  have e6_62 := evenDifference_layer 62 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_28 e6_30 e6_32 e6_34 e6_36 e6_38 e6_40 e6_42 e6_44 e6_46 e6_48 e6_50 e6_52 e6_54 e6_56 e6_58 e6_60 e6_62
  have e12_28 := evenDifference_layer 28 6 6
  have e12_30 := evenDifference_layer 30 6 6
  have e12_32 := evenDifference_layer 32 6 6
  have e12_34 := evenDifference_layer 34 6 6
  have e12_36 := evenDifference_layer 36 6 6
  have e12_38 := evenDifference_layer 38 6 6
  have e12_40 := evenDifference_layer 40 6 6
  have e12_42 := evenDifference_layer 42 6 6
  have e12_44 := evenDifference_layer 44 6 6
  have e12_46 := evenDifference_layer 46 6 6
  have e12_48 := evenDifference_layer 48 6 6
  have e12_50 := evenDifference_layer 50 6 6
  norm_num [evenLayer, evenGrid] at e12_28 e12_30 e12_32 e12_34 e12_36 e12_38 e12_40 e12_42 e12_44 e12_46 e12_48 e12_50
  have e18_28 := evenDifference_layer 28 12 6
  have e18_30 := evenDifference_layer 30 12 6
  have e18_32 := evenDifference_layer 32 12 6
  have e18_34 := evenDifference_layer 34 12 6
  have e18_36 := evenDifference_layer 36 12 6
  have e18_38 := evenDifference_layer 38 12 6
  norm_num [evenLayer, evenGrid] at e18_28 e18_30 e18_32 e18_34 e18_36 e18_38
  have e22_28 := evenDifference_layer 28 18 4
  norm_num [evenLayer, evenGrid] at e22_28
  have e23_28 := evenDifference_layer 28 18 5
  norm_num [evenLayer, evenGrid] at e23_28
  linarith only [e6_28, e6_30, e6_32, e6_34, e6_36, e6_38, e6_40, e6_42,
    e6_44, e6_46, e6_48, e6_50, e6_52, e6_54, e6_56, e6_58,
    e6_60, e6_62, e12_28, e12_30, e12_32, e12_34, e12_36, e12_38,
    e12_40, e12_42, e12_44, e12_46, e12_48, e12_50, e18_28, e18_30,
    e18_32, e18_34, e18_36, e18_38, e22_28, e23_28, h28.1, h30.2,
    h32.1, h34.2, h36.1, h38.2, h40.1, h42.2, h44.1, h46.2,
    h48.1, h50.2, h52.1, h54.2, h56.1, h58.2, h60.1, h62.2,
    h64.1, h66.2, h68.1, h70.2, h72.1, h74.2, gamma_upper_six, log_pi_upper]

#print axioms twentyfour_signed_residual

-- Keep each exact expansion to at most six orders.
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 16384 in
/-- Independent counting estimate on 14 through 46. -/
theorem seventeen_node_count_bound :
    evenDifference 14 16 < 16118 / 10^55 := by
  have h14 := even_log_bounds 6
  have h16 := even_log_bounds 7
  have h18 := even_log_bounds 8
  have h20 := even_log_bounds 9
  have h22 := even_log_bounds 10
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h14 h16 h18 h20 h22 h24 h26 h28 h30 h32 h34 h36 h38 h40 h42 h44 h46
  have e6_14 := evenDifference_layer 14 0 6
  have e6_16 := evenDifference_layer 16 0 6
  have e6_18 := evenDifference_layer 18 0 6
  have e6_20 := evenDifference_layer 20 0 6
  have e6_22 := evenDifference_layer 22 0 6
  have e6_24 := evenDifference_layer 24 0 6
  have e6_26 := evenDifference_layer 26 0 6
  have e6_28 := evenDifference_layer 28 0 6
  have e6_30 := evenDifference_layer 30 0 6
  have e6_32 := evenDifference_layer 32 0 6
  have e6_34 := evenDifference_layer 34 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_14 e6_16 e6_18 e6_20 e6_22 e6_24 e6_26 e6_28 e6_30 e6_32 e6_34
  have e12_14 := evenDifference_layer 14 6 6
  have e12_16 := evenDifference_layer 16 6 6
  have e12_18 := evenDifference_layer 18 6 6
  have e12_20 := evenDifference_layer 20 6 6
  have e12_22 := evenDifference_layer 22 6 6
  norm_num [evenLayer, evenGrid] at e12_14 e12_16 e12_18 e12_20 e12_22
  have e16_14 := evenDifference_layer 14 12 4
  norm_num [evenLayer, evenGrid] at e16_14
  linarith only [e6_14, e6_16, e6_18, e6_20, e6_22, e6_24, e6_26, e6_28,
    e6_30, e6_32, e6_34, e12_14, e12_16, e12_18, e12_20, e12_22,
    e16_14, h14.2, h16.1, h18.2, h20.1, h22.2, h24.1, h26.2,
    h28.1, h30.2, h32.1, h34.2, h36.1, h38.2, h40.1, h42.2,
    h44.1, h46.2, gamma_lower, log_pi_lower]

#print axioms seventeen_node_count_bound

-- Each layer uses at most six new orders, sharing the previous equalities.
set_option maxHeartbeats 320000000 in
set_option maxRecDepth 32768 in
/-- Signed estimate on 34 through 108 with the shared constant retained. -/
theorem thirtyeight_signed_residual :
    evenDifference 34 36 - (9184099213 / 781250) * evenDifference 34 37 <
      17544 / 10^142 := by
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  have h48 := even_log_bounds 23
  have h50 := even_log_bounds 24
  have h52 := even_log_bounds 25
  have h54 := even_log_bounds 26
  have h56 := even_log_bounds 27
  have h58 := even_log_bounds 28
  have h60 := even_log_bounds 29
  have h62 := even_log_bounds 30
  have h64 := even_log_bounds 31
  have h66 := even_log_bounds 32
  have h68 := even_log_bounds 33
  have h70 := even_log_bounds 34
  have h72 := even_log_bounds 35
  have h74 := even_log_bounds 36
  have h76 := even_log_bounds 37
  have h78 := even_log_bounds 38
  have h80 := even_log_bounds 39
  have h82 := even_log_bounds 40
  have h84 := even_log_bounds 41
  have h86 := even_log_bounds 42
  have h88 := even_log_bounds 43
  have h90 := even_log_bounds 44
  have h92 := even_log_bounds 45
  have h94 := even_log_bounds 46
  have h96 := even_log_bounds 47
  have h98 := even_log_bounds 48
  have h100 := even_log_bounds 49
  have h102 := even_log_bounds 50
  have h104 := even_log_bounds 51
  have h106 := even_log_bounds 52
  have h108 := even_log_bounds 53
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54 h56 h58 h60 h62 h64 h66 h68 h70 h72 h74 h76 h78 h80 h82 h84 h86 h88 h90 h92 h94 h96 h98 h100 h102 h104 h106 h108
  have e6_34 := evenDifference_layer 34 0 6
  have e6_36 := evenDifference_layer 36 0 6
  have e6_38 := evenDifference_layer 38 0 6
  have e6_40 := evenDifference_layer 40 0 6
  have e6_42 := evenDifference_layer 42 0 6
  have e6_44 := evenDifference_layer 44 0 6
  have e6_46 := evenDifference_layer 46 0 6
  have e6_48 := evenDifference_layer 48 0 6
  have e6_50 := evenDifference_layer 50 0 6
  have e6_52 := evenDifference_layer 52 0 6
  have e6_54 := evenDifference_layer 54 0 6
  have e6_56 := evenDifference_layer 56 0 6
  have e6_58 := evenDifference_layer 58 0 6
  have e6_60 := evenDifference_layer 60 0 6
  have e6_62 := evenDifference_layer 62 0 6
  have e6_64 := evenDifference_layer 64 0 6
  have e6_66 := evenDifference_layer 66 0 6
  have e6_68 := evenDifference_layer 68 0 6
  have e6_70 := evenDifference_layer 70 0 6
  have e6_72 := evenDifference_layer 72 0 6
  have e6_74 := evenDifference_layer 74 0 6
  have e6_76 := evenDifference_layer 76 0 6
  have e6_78 := evenDifference_layer 78 0 6
  have e6_80 := evenDifference_layer 80 0 6
  have e6_82 := evenDifference_layer 82 0 6
  have e6_84 := evenDifference_layer 84 0 6
  have e6_86 := evenDifference_layer 86 0 6
  have e6_88 := evenDifference_layer 88 0 6
  have e6_90 := evenDifference_layer 90 0 6
  have e6_92 := evenDifference_layer 92 0 6
  have e6_94 := evenDifference_layer 94 0 6
  have e6_96 := evenDifference_layer 96 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_34 e6_36 e6_38 e6_40 e6_42 e6_44 e6_46 e6_48 e6_50 e6_52 e6_54 e6_56 e6_58 e6_60 e6_62 e6_64 e6_66 e6_68 e6_70 e6_72 e6_74 e6_76 e6_78 e6_80 e6_82 e6_84 e6_86 e6_88 e6_90 e6_92 e6_94 e6_96
  have e12_34 := evenDifference_layer 34 6 6
  have e12_36 := evenDifference_layer 36 6 6
  have e12_38 := evenDifference_layer 38 6 6
  have e12_40 := evenDifference_layer 40 6 6
  have e12_42 := evenDifference_layer 42 6 6
  have e12_44 := evenDifference_layer 44 6 6
  have e12_46 := evenDifference_layer 46 6 6
  have e12_48 := evenDifference_layer 48 6 6
  have e12_50 := evenDifference_layer 50 6 6
  have e12_52 := evenDifference_layer 52 6 6
  have e12_54 := evenDifference_layer 54 6 6
  have e12_56 := evenDifference_layer 56 6 6
  have e12_58 := evenDifference_layer 58 6 6
  have e12_60 := evenDifference_layer 60 6 6
  have e12_62 := evenDifference_layer 62 6 6
  have e12_64 := evenDifference_layer 64 6 6
  have e12_66 := evenDifference_layer 66 6 6
  have e12_68 := evenDifference_layer 68 6 6
  have e12_70 := evenDifference_layer 70 6 6
  have e12_72 := evenDifference_layer 72 6 6
  have e12_74 := evenDifference_layer 74 6 6
  have e12_76 := evenDifference_layer 76 6 6
  have e12_78 := evenDifference_layer 78 6 6
  have e12_80 := evenDifference_layer 80 6 6
  have e12_82 := evenDifference_layer 82 6 6
  have e12_84 := evenDifference_layer 84 6 6
  norm_num [evenLayer, evenGrid] at e12_34 e12_36 e12_38 e12_40 e12_42 e12_44 e12_46 e12_48 e12_50 e12_52 e12_54 e12_56 e12_58 e12_60 e12_62 e12_64 e12_66 e12_68 e12_70 e12_72 e12_74 e12_76 e12_78 e12_80 e12_82 e12_84
  have e18_34 := evenDifference_layer 34 12 6
  have e18_36 := evenDifference_layer 36 12 6
  have e18_38 := evenDifference_layer 38 12 6
  have e18_40 := evenDifference_layer 40 12 6
  have e18_42 := evenDifference_layer 42 12 6
  have e18_44 := evenDifference_layer 44 12 6
  have e18_46 := evenDifference_layer 46 12 6
  have e18_48 := evenDifference_layer 48 12 6
  have e18_50 := evenDifference_layer 50 12 6
  have e18_52 := evenDifference_layer 52 12 6
  have e18_54 := evenDifference_layer 54 12 6
  have e18_56 := evenDifference_layer 56 12 6
  have e18_58 := evenDifference_layer 58 12 6
  have e18_60 := evenDifference_layer 60 12 6
  have e18_62 := evenDifference_layer 62 12 6
  have e18_64 := evenDifference_layer 64 12 6
  have e18_66 := evenDifference_layer 66 12 6
  have e18_68 := evenDifference_layer 68 12 6
  have e18_70 := evenDifference_layer 70 12 6
  have e18_72 := evenDifference_layer 72 12 6
  norm_num [evenLayer, evenGrid] at e18_34 e18_36 e18_38 e18_40 e18_42 e18_44 e18_46 e18_48 e18_50 e18_52 e18_54 e18_56 e18_58 e18_60 e18_62 e18_64 e18_66 e18_68 e18_70 e18_72
  have e24_34 := evenDifference_layer 34 18 6
  have e24_36 := evenDifference_layer 36 18 6
  have e24_38 := evenDifference_layer 38 18 6
  have e24_40 := evenDifference_layer 40 18 6
  have e24_42 := evenDifference_layer 42 18 6
  have e24_44 := evenDifference_layer 44 18 6
  have e24_46 := evenDifference_layer 46 18 6
  have e24_48 := evenDifference_layer 48 18 6
  have e24_50 := evenDifference_layer 50 18 6
  have e24_52 := evenDifference_layer 52 18 6
  have e24_54 := evenDifference_layer 54 18 6
  have e24_56 := evenDifference_layer 56 18 6
  have e24_58 := evenDifference_layer 58 18 6
  have e24_60 := evenDifference_layer 60 18 6
  norm_num [evenLayer, evenGrid] at e24_34 e24_36 e24_38 e24_40 e24_42 e24_44 e24_46 e24_48 e24_50 e24_52 e24_54 e24_56 e24_58 e24_60
  have e30_34 := evenDifference_layer 34 24 6
  have e30_36 := evenDifference_layer 36 24 6
  have e30_38 := evenDifference_layer 38 24 6
  have e30_40 := evenDifference_layer 40 24 6
  have e30_42 := evenDifference_layer 42 24 6
  have e30_44 := evenDifference_layer 44 24 6
  have e30_46 := evenDifference_layer 46 24 6
  have e30_48 := evenDifference_layer 48 24 6
  norm_num [evenLayer, evenGrid] at e30_34 e30_36 e30_38 e30_40 e30_42 e30_44 e30_46 e30_48
  have e36_34 := evenDifference_layer 34 30 6
  have e36_36 := evenDifference_layer 36 30 6
  norm_num [evenLayer, evenGrid] at e36_34 e36_36
  have e37_34 := evenDifference_layer 34 36 1
  norm_num [evenLayer, evenGrid] at e37_34
  linarith only [e6_34, e6_36, e6_38, e6_40, e6_42, e6_44, e6_46, e6_48,
    e6_50, e6_52, e6_54, e6_56, e6_58, e6_60, e6_62, e6_64,
    e6_66, e6_68, e6_70, e6_72, e6_74, e6_76, e6_78, e6_80,
    e6_82, e6_84, e6_86, e6_88, e6_90, e6_92, e6_94, e6_96,
    e12_34, e12_36, e12_38, e12_40, e12_42, e12_44, e12_46, e12_48,
    e12_50, e12_52, e12_54, e12_56, e12_58, e12_60, e12_62, e12_64,
    e12_66, e12_68, e12_70, e12_72, e12_74, e12_76, e12_78, e12_80,
    e12_82, e12_84, e18_34, e18_36, e18_38, e18_40, e18_42, e18_44,
    e18_46, e18_48, e18_50, e18_52, e18_54, e18_56, e18_58, e18_60,
    e18_62, e18_64, e18_66, e18_68, e18_70, e18_72, e24_34, e24_36,
    e24_38, e24_40, e24_42, e24_44, e24_46, e24_48, e24_50, e24_52,
    e24_54, e24_56, e24_58, e24_60, e30_34, e30_36, e30_38, e30_40,
    e30_42, e30_44, e30_46, e30_48, e36_34, e36_36, e37_34, h34.1,
    h36.2, h38.1, h40.2, h42.1, h44.2, h46.1, h48.2, h50.1,
    h52.2, h54.1, h56.2, h58.1, h60.2, h62.1, h64.2, h66.1,
    h68.2, h70.1, h72.2, h74.1, h76.2, h78.1, h80.2, h82.1,
    h84.2, h86.1, h88.2, h90.1, h92.2, h94.1, h96.2, h98.1,
    h100.2, h102.1, h104.2, h106.1, h108.2, gamma_upper_six, log_pi_upper]

#print axioms thirtyeight_signed_residual

-- Each layer uses at most six new orders, sharing the previous equalities.
set_option maxHeartbeats 140000000 in
set_option maxRecDepth 32768 in
/-- Independent counting estimate on 14 through 54. -/
theorem twentyone_low_count_bound :
    evenDifference 14 20 < 28222 / 10^69 := by
  have h14 := even_log_bounds 6
  have h16 := even_log_bounds 7
  have h18 := even_log_bounds 8
  have h20 := even_log_bounds 9
  have h22 := even_log_bounds 10
  have h24 := even_log_bounds 11
  have h26 := even_log_bounds 12
  have h28 := even_log_bounds 13
  have h30 := even_log_bounds 14
  have h32 := even_log_bounds 15
  have h34 := even_log_bounds 16
  have h36 := even_log_bounds 17
  have h38 := even_log_bounds 18
  have h40 := even_log_bounds 19
  have h42 := even_log_bounds 20
  have h44 := even_log_bounds 21
  have h46 := even_log_bounds 22
  have h48 := even_log_bounds 23
  have h50 := even_log_bounds 24
  have h52 := even_log_bounds 25
  have h54 := even_log_bounds 26
  norm_num [arch, upperSum, lowerHead, primeHead, harmonic,
    Finset.sum_range_succ] at h14 h16 h18 h20 h22 h24 h26 h28 h30 h32 h34 h36 h38 h40 h42 h44 h46 h48 h50 h52 h54
  have e6_14 := evenDifference_layer 14 0 6
  have e6_16 := evenDifference_layer 16 0 6
  have e6_18 := evenDifference_layer 18 0 6
  have e6_20 := evenDifference_layer 20 0 6
  have e6_22 := evenDifference_layer 22 0 6
  have e6_24 := evenDifference_layer 24 0 6
  have e6_26 := evenDifference_layer 26 0 6
  have e6_28 := evenDifference_layer 28 0 6
  have e6_30 := evenDifference_layer 30 0 6
  have e6_32 := evenDifference_layer 32 0 6
  have e6_34 := evenDifference_layer 34 0 6
  have e6_36 := evenDifference_layer 36 0 6
  have e6_38 := evenDifference_layer 38 0 6
  have e6_40 := evenDifference_layer 40 0 6
  have e6_42 := evenDifference_layer 42 0 6
  norm_num [evenLayer, evenGrid, evenDifference_zero, xiReading] at e6_14 e6_16 e6_18 e6_20 e6_22 e6_24 e6_26 e6_28 e6_30 e6_32 e6_34 e6_36 e6_38 e6_40 e6_42
  have e12_14 := evenDifference_layer 14 6 6
  have e12_16 := evenDifference_layer 16 6 6
  have e12_18 := evenDifference_layer 18 6 6
  have e12_20 := evenDifference_layer 20 6 6
  have e12_22 := evenDifference_layer 22 6 6
  have e12_24 := evenDifference_layer 24 6 6
  have e12_26 := evenDifference_layer 26 6 6
  have e12_28 := evenDifference_layer 28 6 6
  have e12_30 := evenDifference_layer 30 6 6
  norm_num [evenLayer, evenGrid] at e12_14 e12_16 e12_18 e12_20 e12_22 e12_24 e12_26 e12_28 e12_30
  have e18_14 := evenDifference_layer 14 12 6
  have e18_16 := evenDifference_layer 16 12 6
  have e18_18 := evenDifference_layer 18 12 6
  norm_num [evenLayer, evenGrid] at e18_14 e18_16 e18_18
  have e20_14 := evenDifference_layer 14 18 2
  norm_num [evenLayer, evenGrid] at e20_14
  linarith only [e6_14, e6_16, e6_18, e6_20, e6_22, e6_24, e6_26, e6_28,
    e6_30, e6_32, e6_34, e6_36, e6_38, e6_40, e6_42, e12_14,
    e12_16, e12_18, e12_20, e12_22, e12_24, e12_26, e12_28, e12_30,
    e18_14, e18_16, e18_18, e20_14, h14.2, h16.1, h18.2, h20.1,
    h22.2, h24.1, h26.2, h28.1, h30.2, h32.1, h34.2, h36.1,
    h38.2, h40.1, h42.2, h44.1, h46.2, h48.1, h50.2, h52.1,
    h54.2, gamma_lower, log_pi_lower]

#print axioms twentyone_low_count_bound

/-- Expanded form for further rational grids, retaining the common constant. -/
theorem edge_grid_input (k : ℕ) :
    let s := 2 * (k+1)
    let a := 1 / (s : ℝ) + 1 / ((s : ℝ) - 1) + ((harmonic k : ℚ) : ℝ)/2
    let f := (logDeriv xi (s : ℂ)).re + (Real.eulerMascheroniConstant + Real.log Real.pi)/2
    a - (693147181 / 10^9 / (2 : ℝ)^s + (109862 / 100000) / (3 : ℝ)^s +
      693147181 / 10^9 / (4 : ℝ)^s + 2 / (5 : ℝ)^s + (3 / 5) * (1 / (6 : ℝ)^(s-2))) ≤ f ∧
    f ≤ a - (693147180 / 10^9 / (2 : ℝ)^s + (10986 / 10000) / (3 : ℝ)^s +
      693147180 / 10^9 / (4 : ℝ)^s) :=
  even_log_bounds k

theorem edge_gamma_interval :
    (577215 / 10^6 : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < 577216 / 10^6 :=
  ⟨gamma_lower, gamma_upper_six⟩

end RiemannResearch.Analysis.XiEvenGridCertificate
