/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualRationalLandauRightLine
import RiemannResearch.Analysis.PrimeRectangleTruncation
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# A finite prime-power upper on an integer real Dirichlet line

At an integer s≥2, the tail after n=X is at most the σ=2 coefficient tail
times (X+1)^(2−s). This controls the actual −ζ′(s)/ζ(s) used in the
real-axis xi zero-count budget.
-/

noncomputable section
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.IntegerPrimeDirichletTail

open ZeroOrdinate

def coeff (s n : ℕ) : ℝ := (Λ n : ℝ) / (n : ℝ) ^ s

theorem coeff_nonneg (s n : ℕ) : 0 ≤ coeff s n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (pow_nonneg (Nat.cast_nonneg _) _)

private theorem term_integer_eq {s : ℕ} (hs : 0 < s) (n : ℕ) :
    LSeries.term (fun j => (Λ j : ℂ)) (s : ℂ) n = (coeff s n : ℂ) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [LSeries.term_of_ne_zero' hs', Complex.cpow_natCast]
  simp only [coeff, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]

theorem coeff_summable {s : ℕ} (hs : 2 ≤ s) : Summable (coeff s) := by
  have h1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hL : LSeriesSummable (fun j => (Λ j : ℂ)) (s : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using h1)
  have hn : Summable (fun n : ℕ => ‖LSeries.term (fun j => (Λ j : ℂ)) (s : ℂ) n‖) :=
    summable_norm_iff.mpr hL
  refine hn.congr fun n => ?_
  rw [term_integer_eq (by omega), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (coeff_nonneg s n)]

theorem primeSum_eq {s : ℕ} (hs : 2 ≤ s) :
    (∑' n : ℕ, coeff s n) = (-(logDeriv riemannZeta (s : ℂ))).re := by
  have h1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hL : -logDeriv riemannZeta (s : ℂ) = LSeries (fun j => (Λ j : ℂ)) (s : ℂ) := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (by simpa using h1 : 1 < (s : ℂ).re)
    rw [logDeriv, Pi.div_apply, h]
    ring
  have hc : (∑' n : ℕ, (coeff s n : ℂ)) = -logDeriv riemannZeta (s : ℂ) := by
    rw [hL, LSeries]
    exact tsum_congr fun n => (term_integer_eq (by omega) n).symm
  have h := congrArg Complex.re hc
  rw [← Complex.ofReal_tsum (coeff s)] at h
  simpa only [Complex.ofReal_re] using h

/-- The σ=2 tail bounds the prime terms past X with an extra (X+1)^(2−s). -/
theorem coeff_tail_le {s X : ℕ} (hs : 2 ≤ s) (hX : 2 ≤ X) :
    ∑' k : ℕ, coeff s (k+(X+1)) ≤ ((1 + Real.log X)/X) * (1/(X+1 : ℝ)^(s-2)) := by
  have hx : 0 < (X+1 : ℝ) := by positivity
  have hmajor (k : ℕ) : coeff s (k+(X+1)) ≤
      mangoldtSquareCoeff (k+(X+1)) * (1/(X+1 : ℝ)^(s-2)) := by
    let n : ℝ := ((k+(X+1) : ℕ) : ℝ)
    have hn : (X+1 : ℝ) ≤ n := by dsimp [n]; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) k]
    have hnp := hx.trans_le hn
    have hpow := pow_le_pow_left₀ hx.le hn (s-2)
    have hden := mul_le_mul_of_nonneg_left hpow (sq_nonneg n)
    have hright : n^2 * n^(s-2) = n^s := by rw [← pow_add, show 2+(s-2)=s by omega]
    rw [hright] at hden
    have hscaled := div_le_div_of_nonneg_left (ArithmeticFunction.vonMangoldt_nonneg (n:=k+(X+1)))
      (by positivity : 0 < n^2*(X+1 : ℝ)^(s-2)) hden
    change (Λ (k+(X+1)) : ℝ)/n^s ≤ ((Λ (k+(X+1)) : ℝ)/n^2) * (1/(X+1:ℝ)^(s-2))
    refine hscaled.trans_eq ?_
    field_simp [hnp.ne', (pow_pos hx (s - 2)).ne'] <;> ring
  have htail := (summable_nat_add_iff (X+1)).2 (coeff_summable hs)
  have hb : Summable (fun k : ℕ => mangoldtSquareCoeff (k+(X+1)) * (1/(X+1:ℝ)^(s-2))) :=
    ((summable_nat_add_iff (X+1)).2 summable_mangoldtSquareCoeff).mul_right _
  have h := htail.tsum_le_tsum hmajor hb
  rw [tsum_mul_right] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mangoldtSquareCoeff_tail_le hX) (by positivity))

theorem primeSum_le_head_tail {s X : ℕ} (hs : 2 ≤ s) (hX : 2 ≤ X) :
    (∑' n : ℕ, coeff s n) ≤ (∑ n ∈ Finset.range (X+1), coeff s n) +
      ((1+Real.log X)/X) * (1/(X+1 : ℝ)^(s-2)) := by
  rw [← (coeff_summable hs).sum_add_tsum_nat_add (X+1)]
  exact add_le_add (le_refl _) (coeff_tail_le hs hX)

/--
info: 'RiemannResearch.Analysis.IntegerPrimeDirichletTail.primeSum_le_head_tail' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeSum_le_head_tail

end RiemannResearch.Analysis.IntegerPrimeDirichletTail
