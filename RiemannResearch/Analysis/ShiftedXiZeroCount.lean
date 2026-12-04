/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.ShiftedXiPrimeEvaluation
import RiemannResearch.RH.WeilSpectralPairing
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree

/-!
# An unconditional two-line prime-power certificate through height 14.85

The signed xi formula turns the difference of the normalized real lines at 1
and 10 into a sum of positive weights for all actual zeros. Every positive
occurrence is accompanied by its distinct one-minus partner of equal order.
Two positive occurrences below 14.85 would exceed the certified prime-side upper.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.ShiftedXiZeroCount

open ActualZeroOrdinate ActualZeroHorizontalEnergy ActualZeroReciprocalConstant
open RealXiPrimeCountBudget ShiftedXiPrimeEvaluation

theorem readings_one_ten : xiReading (1/2) - xiReading (19/2) = twoLineValue := by
  unfold xiReading twoLineValue
  norm_num only [show (1/2 : ℝ)+1/2=1 by norm_num, show (19/2 : ℝ)+1/2=10 by norm_num,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [logDeriv_xi_one_eq_constant]
  norm_num [Complex.div_re] <;> ring

theorem one_ten_count_budget {T H : ℝ} (hT : T ≤ H) (hH : 0 ≤ H) :
    2 * (Zeta23.Ncount 0 T : ℝ) * (90 / ((H^2+1)*(H^2+100))) ≤ twoLineValue := by
  have h := positive_count_budget (q:=1/2) (r:=19/2) (by norm_num) (by norm_num) hT hH
  rw [readings_one_ten] at h
  norm_num only at h
  exact h

/-- An explicit prime-side strict count bound at every nonnegative comparison height. -/
theorem count_lt_explicit {T H : ℝ} (hT : T ≤ H) (hH : 0 ≤ H) :
    (Zeta23.Ncount 0 T : ℝ) < (253 / 9000000 : ℝ) * ((H^2+1)*(H^2+100)) := by
  have h := one_ten_count_budget hT hH
  have hd : 0 < (H^2+1)*(H^2+100) := by positivity
  have h' : (2 * (Zeta23.Ncount 0 T : ℝ) * 90) / ((H^2+1)*(H^2+100)) ≤ twoLineValue := by
    simpa only [mul_div_assoc] using h
  have he := (div_le_iff₀ hd).mp h'
  have hu := mul_lt_mul_of_pos_right twoLineValue_lt hd
  linarith only [he,hu]

/-- The same prime-side inequality excludes every positive ordinate through 12. -/
theorem count_zero_through_twelve {T : ℝ} (hT : T ≤ 12) : Zeta23.Ncount 0 T = 0 := by
  have h := count_lt_explicit hT (by norm_num)
  by_contra hn
  have hp : (1 : ℝ) ≤ (Zeta23.Ncount 0 T : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  norm_num at h
  linarith only [hp,h]

theorem cutoff_empty_through_twelve {T : ℝ} (hT : T ≤ 12) : cutoff T = ∅ :=
  cutoff_empty_of_count_zero (count_zero_through_twelve hT)

/-- Actual positive-height count through 297/20, with full analytic multiplicity. -/
theorem count_le_one_through_297_div_20 {T : ℝ} (hT : T ≤ 297/20) : Zeta23.Ncount 0 T ≤ 1 := by
  have h := one_ten_count_budget hT (by norm_num)
  by_contra! hn
  have hn' : 2 ≤ Zeta23.Ncount 0 T := by omega
  have htwo : (2 : ℝ) ≤ (Zeta23.Ncount 0 T : ℝ) := by exact_mod_cast hn'
  norm_num at h
  linarith only [htwo,h,twoLineValue_lt]

/-- Every nontrivial positive-height zero in the certified interval is simple and on the line. -/
theorem simple_on_line_through_297_div_20 {T : ℝ} (hT : T ≤ 297/20)
    {ρ : ℂ} (hρ : ρ ∈ cutoff T) : zeroMult ρ = 1 ∧ ρ.re = 1/2 :=
  simple_on_line_of_count_le_one (count_le_one_through_297_div_20 hT) hρ

/--
info: 'RiemannResearch.Analysis.ShiftedXiZeroCount.simple_on_line_through_297_div_20' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_on_line_through_297_div_20

end RiemannResearch.Analysis.ShiftedXiZeroCount
