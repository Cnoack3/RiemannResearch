/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.XiPrimeDividedDifferences
import RiemannResearch.Analysis.XiFirstOrdinatePrimeTest
import RiemannResearch.Analysis.XiSixPrimeBudget
import Mathlib.Tactic.IntervalCases

/-!
# The first positive zeta ordinate from six real prime evaluations

At six separated even arguments of the completed logarithmic derivative, an
integer combination of real prime-power sums is positive. Its exact coefficient
identity violates the moment ratio forced by the absence of zeros through
height fifteen. The two-line count budget forces simplicity and uniqueness.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped BigOperators
namespace RiemannResearch.Analysis.XiFirstOrdinateCertificate

open ActualZeroOrdinate ActualZeroHorizontalEnergy ActualZeroReciprocalConstant RealXiPrimeCountBudget
open InterlacedXiKernels XiPrimeDividedDifferences XiFirstOrdinatePrimeTest XiSixPrimeBudget
open RiemannResearch.RH.WeilExplicitFormula

def sampleNode : ℕ → ℝ
  | 0 => 15/2
  | 1 => 19/2
  | 2 => 23/2
  | 3 => 31/2
  | 4 => 39/2
  | _ => 47/2

theorem sampleNodes_separated : Separated sampleNode 6 := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [sampleNode]
  · intro i j hij hj
    have hi := hij.trans hj
    interval_cases j <;> interval_cases i <;> norm_num [sampleNode] at *

-- Normalizing the two recursions expands all their signed rational coefficients.
set_option maxHeartbeats 1200000 in
/-- The integer prime test is an exact linear combination of two successive
divided differences. The factor 777 is the height-fifteen boundary value. -/
theorem sampleTest_eq_dividedDifferences (f : ℝ → ℝ) :
    sampleTest f = 2384391465379123200 *
      (777 * dividedDifference 5 sampleNode (fun i => f (sampleNode i)) -
        dividedDifference 4 sampleNode (fun i => f (sampleNode i))) := by
  norm_num [sampleTest,dividedDifference,sampleNode]
  <;> ring

/-- At least one actual nontrivial zero has absolute ordinate strictly below fifteen. -/
theorem exists_abs_ordinate_lt_fifteen : ∃ z : ActualZero, |(z : ℂ).im| < 15 := by
  apply exists_zero_below_of_moment_ratio (n:=4) (q:=sampleNode) sampleNodes_separated
    (C:=777) (by norm_num) (by norm_num) (by norm_num [sampleNode])
  have h := six_real_line_test_positive
  rw [sampleTest_eq_dividedDifferences] at h
  linarith only [h]

/-- Both signs of the ordinate give the same positive-height occurrence count. -/
theorem count_through_fifteen_eq_one : Zeta23.Ncount 0 15 = 1 := by
  obtain ⟨z,hz⟩ := exists_abs_ordinate_lt_fifteen
  have hu := count_le_one_through_fifteen (T:=15) le_rfl
  by_contra hn
  have hn' : Zeta23.Ncount 0 15 = 0 := by omega
  exact (not_lt_of_ge (abs_im_gt_of_cutoff_empty (cutoff_empty_of_count_zero hn') z).le) hz

/-- The first positive nontrivial zero belongs to (12.4,15], lies on the
critical line, and has analytic order one. The entire cutoff is a singleton. -/
theorem unique_first_ordinate :
    ∃ ρ : ℂ, cutoff 15 = {ρ} ∧ 62/5 < ρ.im ∧ ρ.im ≤ 15 ∧
      ρ.re = 1/2 ∧ zeroMult ρ = 1 := by
  classical
  have hn := count_through_fifteen_eq_one
  rw [count_eq_sum] at hn
  have hcard : (cutoff 15).card ≤ 1 := calc
    _ = ∑ z ∈ cutoff 15, 1 := by simp
    _ ≤ ∑ z ∈ cutoff 15, zeroMult z := Finset.sum_le_sum fun z hz => multiplicity_pos hz
    _ = 1 := hn
  have hne : cutoff 15 ≠ ∅ := by intro h; rw [h] at hn; simp at hn
  have hcard' := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨ρ,hρ⟩ := Finset.card_eq_one.mp (by omega : (cutoff 15).card = 1)
  have hm : ρ ∈ cutoff 15 := by simp [hρ]
  have hline := simple_on_line_through_fifteen le_rfl hm
  obtain ⟨hz,hpos,hmax⟩ := mem_cutoff.mp hm
  have hmin : 62/5 < ρ.im := by
    by_contra! hh
    have hm' : ρ ∈ cutoff (62 / 5) := mem_cutoff.mpr ⟨hz, hpos, hh⟩
    have hs := Finset.single_le_sum (f:=zeroMult) (fun _ _ => Nat.zero_le _) hm'
    rw [← count_eq_sum,count_zero_through_62_div_5 le_rfl] at hs
    have hp := multiplicity_pos hm'
    omega
  exact ⟨ρ,hρ,hmin,hmax,hline.2,hline.1⟩

/--
info: 'RiemannResearch.Analysis.XiFirstOrdinateCertificate.unique_first_ordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unique_first_ordinate

end RiemannResearch.Analysis.XiFirstOrdinateCertificate
