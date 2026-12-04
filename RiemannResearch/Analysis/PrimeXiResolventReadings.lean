/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.XiPrimeDividedDifferences
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Prime-power evaluation at every separated real grid

For each positive real node q > 1/2 the xi reading is explicitly the
archimedean term minus a convergent von Mangoldt series, divided by q.
The node q = 1/2 uses the removable endpoint of the completed xi
function. The same formulas evaluate every order of divided difference.
-/

noncomputable section
open scoped BigOperators ArithmeticFunction
namespace RiemannResearch.Analysis.XiPrimeDividedDifferences

open Zeta23 Zeta23.XiPrime ActualZeroReciprocalConstant
open ActualZeroOrdinate ActualZeroHorizontalEnergy InterlacedXiKernels RealXiPrimeCountBudget

/-- A real coefficient at a real abscissa, supported on prime powers by Λ. -/
def realPrimeCoeff (σ : ℝ) (n : ℕ) : ℝ :=
  (Λ n : ℝ) / (n : ℝ) ^ σ

private theorem realPrimeTerm {σ : ℝ} (hs : 1 < σ) (n : ℕ) :
    LSeries.term (fun j => (Λ j : ℂ)) (σ : ℂ) n = (realPrimeCoeff σ n : ℂ) := by
  have hs' : (σ : ℂ) ≠ 0 := by exact_mod_cast (show σ ≠ 0 by linarith)
  rw [LSeries.term_of_ne_zero' hs', realPrimeCoeff, Complex.ofReal_div,
    Complex.ofReal_cpow (Nat.cast_nonneg _) σ, Complex.ofReal_natCast]

/-- At every real abscissa σ > 1 the full real von Mangoldt series
converges to the negative real logarithmic derivative of ζ. -/
theorem realPrimeCoeff_hasSum {σ : ℝ} (hs : 1 < σ) :
    HasSum (realPrimeCoeff σ) (-(logDeriv riemannZeta (σ : ℂ)).re) := by
  have hs' : 1 < (σ : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  have hm := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs'
  have hv : -logDeriv riemannZeta (σ : ℂ) =
      LSeries (fun j => (Λ j : ℂ)) (σ : ℂ) := by
    rw [logDeriv, Pi.div_apply, hm]
    ring
  have hc : HasSum (LSeries.term (fun j => (Λ j : ℂ)) (σ : ℂ))
      (-logDeriv riemannZeta (σ : ℂ)) := by
    rw [hv]
    exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs').hasSum
  have hr := Complex.hasSum_re hc
  simpa only [realPrimeTerm hs, Complex.ofReal_re, Complex.neg_re] using hr

/-- The removable endpoint has its closed xi value. All nodes to its right
use the convergent prime powers and the exact archimedean factor. -/
def primeReading (q : ℝ) : ℝ :=
  if q = 1 / 2 then reciprocalConstant else
    ((Lfn ((q + 1 / 2 : ℝ) : ℂ)).re - ∑' n : ℕ, realPrimeCoeff (q + 1 / 2) n) / q

theorem xiReading_eq_primeReading {q : ℝ} (hq : 1 / 2 ≤ q) : xiReading q = primeReading q := by
  by_cases he : q = 1 / 2
  · subst q
    rw [primeReading, if_pos rfl, xiReading, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Complex.ofReal_one, logDeriv_xi_one_eq_constant]
    norm_num [Complex.div_re]
    ring
  · let σ := q + 1 / 2
    have hs : 1 < σ := by dsimp [σ]; linarith only [lt_of_le_of_ne hq (Ne.symm he)]
    have hs' : 1 < (σ : ℂ).re := by simpa only [Complex.ofReal_re] using hs
    have hne : (σ : ℂ) ≠ 1 := by
      intro h
      rw [h] at hs'
      norm_num at hs'
    have ht := congrArg Complex.re (logDeriv_xi_eq (lt_trans (by norm_num) hs') hne
      (riemannZeta_ne_zero_of_one_le_re hs'.le))
    rw [Complex.add_re] at ht
    rw [primeReading, if_neg he, xiReading, (realPrimeCoeff_hasSum hs).tsum_eq]
    change (logDeriv xi (σ : ℂ)).re / q =
      ((Lfn (σ : ℂ)).re - -(logDeriv riemannZeta (σ : ℂ)).re) / q
    rw [ht]
    ring

/-- An exact prime-power evaluation of the full actual-zero sum on every
separated real grid, for every order of signed divided difference. -/
theorem actual_prime_dividedDifference_hasSum {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1)) :
    HasSum (zeroProductWeight q (n + 1))
      (dividedDifference n q (fun i => primeReading (q i))) := by
  apply dividedDifference_hasSum (fun ρ : ActualZero => (zeroMult (ρ : ℂ) : ℝ))
    (fun ρ => (ρ : ℂ).re - 1 / 2) (fun ρ => (ρ : ℂ).im)
    (fun ρ => abs_lt.mpr ⟨by linarith [ρ.property.2.1], by linarith [ρ.property.2.2]⟩) n hq
  intro i hi
  rw [← xiReading_eq_primeReading (hq.1 i hi)]
  exact actual_reading_hasSum (hq.1 i hi)

theorem dividedDifference_xi_eq_prime {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1)) :
    dividedDifference n q (fun i => xiReading (q i)) =
      dividedDifference n q (fun i => primeReading (q i)) :=
  (actual_dividedDifference_hasSum hq).unique (actual_prime_dividedDifference_hasSum hq)

/-- Strict arithmetic separation of consecutive prime evaluations detects
an actual nontrivial zero with absolute ordinate less than T. -/
theorem exists_zero_below_of_prime_moment_ratio {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 2))
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 < C)
    (hbound : C ≤ (q (n + 1)) ^ 2 + T ^ 2 - 1 / 4)
    (hgap : dividedDifference n q (fun i => primeReading (q i)) <
      C * dividedDifference (n + 1) q (fun i => primeReading (q i))) :
    ∃ ρ : ActualZero, |(ρ : ℂ).im| < T := by
  apply exists_zero_below_of_moment_ratio hq hT hC hbound
  rw [dividedDifference_xi_eq_prime (hq.of_le (Nat.le_succ (n + 1))),
    dividedDifference_xi_eq_prime hq]
  exact hgap

/--
info: 'RiemannResearch.Analysis.XiPrimeDividedDifferences.actual_prime_dividedDifference_hasSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms actual_prime_dividedDifference_hasSum

end RiemannResearch.Analysis.XiPrimeDividedDifferences
