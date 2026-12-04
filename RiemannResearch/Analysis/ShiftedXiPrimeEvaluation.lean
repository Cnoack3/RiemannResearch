/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.Analysis.IntegerPrimeDirichletTail
import RiemannResearch.RH.DigammaAsymptotic
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The prime-power evaluation of the two real xi lines

The normalized evaluation at σ=10 has a small, absolutely convergent prime-power
term. Separate n=2 and bound the n≥3 terms by 3⁻⁸ times the known σ=2 tail.
Together with the endpoint constant and the integer digamma value this gives an
explicit rational upper bound for the positive two-line zero sum.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.ShiftedXiPrimeEvaluation

open IntegerPrimeDirichletTail ActualZeroReciprocalConstant

/-- The Euler product and the integer digamma value give a fully real xi reading. -/
theorem logDeriv_xi_even_re (k : ℕ) :
    (logDeriv xi ((2 * (k+1) : ℕ) : ℂ)).re =
      1 / ((2 * (k+1) : ℕ) : ℝ) + 1 / (((2 * (k+1) : ℕ) : ℝ)-1) +
      ((harmonic k : ℚ) : ℝ)/2 - Real.eulerMascheroniConstant/2 - Real.log Real.pi/2 -
        ∑' n : ℕ, coeff (2*(k+1)) n := by
  let S : ℕ := 2*(k+1)
  have hS : 2 ≤ S := by dsimp [S]; omega
  have hRe : 1 < (S : ℂ).re := by simpa using (show (1:ℝ) < (S : ℝ) by exact_mod_cast (by omega : 1 < S))
  have hne : (S : ℂ) ≠ 1 := by intro he; rw [he] at hRe; norm_num at hRe
  have hζ : riemannZeta (S : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hRe.le
  have hhalf : (S : ℂ)/2 = (k : ℂ)+1 := by dsimp [S]; push_cast; ring
  have hconst : Lfn (S : ℂ) = ((1/(S:ℝ) + 1/((S:ℝ)-1) + ((harmonic k:ℚ):ℝ)/2 -
      Real.eulerMascheroniConstant/2 - Real.log Real.pi/2 : ℝ) : ℂ) := by
    rw [Lfn_eq_digamma (by linarith), hhalf, RiemannResearch.RH.DigammaAsymptotic.digamma_nat_add_one]
    push_cast
    ring
  have h := congrArg Complex.re (logDeriv_xi_eq (lt_trans (by norm_num) hRe) hne hζ)
  rw [hconst, Complex.add_re, Complex.ofReal_re] at h
  have hp := primeSum_eq hS
  rw [Complex.neg_re] at hp
  change (logDeriv xi (S : ℂ)).re =
    1/(S:ℝ)+1/((S:ℝ)-1)+((harmonic k:ℚ):ℝ)/2-Real.eulerMascheroniConstant/2-
    Real.log Real.pi/2- ∑' n : ℕ, coeff S n
  linarith only [h,hp]

theorem primeTen_le_one_thousandth : (∑' n : ℕ, coeff 10 n) ≤ 1/1000 := by
  have hlog : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
  have head : ∑ n ∈ Finset.range 3, coeff 10 n ≤ (7/10)/1024 := by
    have h₂ := ArithmeticFunction.vonMangoldt_le_log (n := 2)
    norm_num [Finset.sum_range_succ, coeff, ArithmeticFunction.vonMangoldt_apply_one]
    norm_num only [Nat.cast_ofNat] at h₂
    linarith only [h₂,hlog]
  have ht := primeSum_le_head_tail (s:=10) (X:=2) (by norm_num) (by norm_num)
  norm_num only [Nat.reduceAdd,Nat.reduceSub,Nat.cast_ofNat] at ht
  norm_num at ht
  linarith only [head,ht,hlog]

/-- The complete (real) normalized difference at the endpoints σ=1 and σ=10. -/
def twoLineValue : ℝ :=
  reciprocalConstant - (logDeriv xi (10 : ℂ)).re / (19 / 2)

theorem twoLineValue_eq_primes :
    twoLineValue = 2 - 2*Real.log 2 + (20/19)*Real.eulerMascheroniConstant -
      (18/19)*Real.log Real.pi - (2/19)*(1/10+1/9+25/24) + (2/19)*(∑' n : ℕ, coeff 10 n) := by
  have hd := logDeriv_xi_even_re 4
  norm_num [harmonic, Finset.sum_range_succ] at hd
  have hl : Real.log (4*Real.pi) = 2*Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [twoLineValue, reciprocalConstant, hl]
  linarith only [hd]

/-- The remainder is below 253/50000 by certified real and prime-power bounds. -/
theorem twoLineValue_lt : twoLineValue < 253/50000 := by
  rw [twoLineValue_eq_primes]
  linarith only [ActualZeroReciprocalConstant.log_pi_lower, Real.log_two_gt_d9,
    ActualZeroReciprocalConstant.euler_gamma_upper, primeTen_le_one_thousandth]

/--
info: 'RiemannResearch.Analysis.ShiftedXiPrimeEvaluation.twoLineValue_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twoLineValue_lt

end RiemannResearch.Analysis.ShiftedXiPrimeEvaluation
