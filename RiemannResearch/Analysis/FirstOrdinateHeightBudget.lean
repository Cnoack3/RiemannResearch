/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.SplitXiPrimeHeightBudget
import RiemannResearch.Analysis.XiPrimeDividedCount
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Finite signed zero windows from a known critical first occurrence

The selected first zero pays the critical-line product at every order of
divided difference. Its analytic order is removed from the uniform charge.
The two-node specialization uses the prime evaluations at σ = 1 and 6.

The two-node refinement is due to Christian Noack. G. Hiary, S. Ireland and
M. Kyi, arXiv:2408.00187, §§3–5, use logarithmic derivatives and a residual
budget to verify zero windows. J. Büthe, arXiv:1308.6704, §4, treats
completeness using the Weil–Barner explicit formula. For an independent
interval-arithmetic verification at much greater height see D. Platt and
T. Trudgian, DOI 10.1112/blms.12460. These are methodological references.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped BigOperators
namespace RiemannResearch.Analysis.FirstOrdinateHeightBudget

open ActualZeroOrdinate ActualZeroHorizontalEnergy InterlacedXiKernels
open RealXiPrimeCountBudget XiPrimeDividedDifferences XiSixPrimeBudget
open XiFirstOrdinateCertificate SplitXiPrimeHeightBudget

private theorem first_count_pos : 0 < Zeta23.Ncount 0 15 := by
  rw [count_through_fifteen_eq_one]
  decide

/-- The earlier split count with its initial-occurrence hypothesis discharged. -/
theorem count_le_two_through_451_div_25 : Zeta23.Ncount 0 (451 / 25) ≤ 2 :=
  count_le_two_through_451_div_25_of_count_pos first_count_pos

/-- Signed version of the unconditional 18.04 certificate. -/
theorem simple_critical_through_451_div_25 (ρ : ActualZero) (hρ : |(ρ : ℂ).im| ≤ 451 / 25) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 :=
  simple_on_line_of_abs_im_le_451_div_25 first_count_pos ρ hρ

/-- On any separated grid select the unique first zero. All other positive
occurrences pay the uniform strip weight, with their full analytic orders. -/
theorem first_ordinate_prime_budget {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1))
    {T G : ℝ} (hT : 15 ≤ T) (hG : ∀ ρ ∈ cutoff 15, ρ.im ≤ G) :
    2 * (((Zeta23.Ncount 0 T : ℝ) - 1) * (1 / denominatorProduct q (n + 1) (1 / 2) T) +
      1 / denominatorProduct q (n + 1) 0 G) ≤
      dividedDifference n q (fun i => primeReading (q i)) := by
  classical
  obtain ⟨ρ, hs, _, _, hline, hm⟩ := unique_first_ordinate
  have hρ : ρ ∈ cutoff 15 := by simp [hs]
  obtain ⟨hz, hp, hu⟩ := mem_cutoff.mp hρ
  let z : ↥(cutoff T) := ⟨ρ, mem_cutoff.mpr ⟨hz, hp, hu.trans hT⟩⟩
  have hstrip (i : ↥(cutoff T)) : |i.1.re - 1 / 2| ≤ 1 / 2 := by
    have h := (mem_cutoff.mp i.2).1
    exact abs_le.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  have h := prime_count_bound_one_refined hq (T := T) le_rfl hstrip z
    (B := 0) (G := G) (by change |ρ.re - 1 / 2| ≤ 0; simp [hline])
    (by change |ρ.im| ≤ G; rw [abs_of_pos hp]; exact hG ρ hρ)
  simpa only [z, hm, Nat.cast_one, one_mul] using h

private def twoNodes : ℕ → ℝ
  | 0 => 1 / 2
  | _ + 1 => 11 / 2

private theorem twoNodes_separated : Separated twoNodes 2 := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [twoNodes]
  · intro i j hij hj
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst i
    subst j
    norm_num [twoNodes]

/-- Exact strict arithmetic margin for the two additional occurrences. -/
theorem two_line_charge_1817_div_100 :
    (2033 / 1000000 : ℝ) <
      2 * (30 / ((225 + 1 / 4) * (225 + 121 / 4)) +
        2 * (30 / (((1817 / 100 : ℝ)^2 + 1) * ((1817 / 100 : ℝ)^2 + 36)))) := by
  norm_num

/-- The third positive occurrence through 18.17 would exceed the prime budget. -/
theorem count_le_two_through_1817_div_100 : Zeta23.Ncount 0 (1817 / 100) ≤ 2 := by
  have h := first_ordinate_prime_budget (n := 1) twoNodes_separated
    (T := 1817 / 100) (G := 15) (by norm_num) (fun ρ hρ => (mem_cutoff.mp hρ).2.2)
  rw [← dividedDifference_xi_eq_prime (n := 1) twoNodes_separated] at h
  norm_num [denominatorProduct, Finset.prod_range_succ, dividedDifference, twoNodes] at h
  by_contra! hn
  have hn' : (3 : ℝ) ≤ (Zeta23.Ncount 0 (1817 / 100) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ Zeta23.Ncount 0 (1817 / 100))
  linarith only [h, hn', readings_one_six_lt, two_line_charge_1817_div_100]

/-- Every signed zero through 18.17 is simple and lies on the critical line. -/
theorem simple_critical_through_1817_div_100 (ρ : ActualZero)
    (hρ : |(ρ : ℂ).im| ≤ 1817 / 100) : zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 :=
  simple_on_line_of_abs_im_le_of_count_le_two (by norm_num) first_count_pos
    count_le_two_through_1817_div_100 ρ hρ

/--
info: 'RiemannResearch.Analysis.FirstOrdinateHeightBudget.simple_critical_through_1817_div_100' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_critical_through_1817_div_100

end RiemannResearch.Analysis.FirstOrdinateHeightBudget
