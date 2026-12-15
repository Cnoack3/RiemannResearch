/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FirstOrdinateHeightBudget
import RiemannResearch.Analysis.XiEvenGridCertificate
import RiemannResearch.Analysis.PrimeXiResolventReadings
import Mathlib.Tactic.NormNum

/-!
# A bracket for the first positive ordinate and a signed window through 20.14

The nine-node readings bound the first ordinate from both sides. The
four-node reading charges this occurrence at its critical-line weight
and charges every remaining occurrence throughout the strip.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
namespace RiemannResearch.Analysis.XiEvenGridZeroWindow

open ActualZeroOrdinate ActualZeroHorizontalEnergy InterlacedXiKernels
open XiFirstOrdinateCertificate XiPrimeDividedDifferences XiSixPrimeBudget
open XiEvenGridCertificate FirstOrdinateHeightBudget SplitXiPrimeHeightBudget

private theorem first_lt_73_div_5 {ρ : ℂ} (hρ : ρ ∈ cutoff 15) : ρ.im < 73 / 5 := by
  have hs := evenGrid_separated (s := 12) (by decide) 9
  obtain ⟨z, hz⟩ := exists_zero_below_of_moment_ratio (n := 7) hs
    (T := 73 / 5) (C := 24229 / 25) (by norm_num) (by norm_num) (by norm_num [evenGrid])
    even_grid_reading_bounds.2.1
  have hne : (cutoff |(z : ℂ).im|).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    (lt_irrefl _ (abs_im_gt_of_cutoff_empty he z))
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hzero, hpos, hu⟩ := mem_cutoff.mp hw
  have hw' : w.im < 73 / 5 := hu.trans_lt hz
  have hw15 : w ∈ cutoff 15 := mem_cutoff.mpr ⟨hzero, hpos, by linarith only [hw']⟩
  obtain ⟨r, hr, _⟩ := unique_first_ordinate
  rw [hr, Finset.mem_singleton] at hw15 hρ
  simpa only [hw15.trans hρ.symm] using hw'

/-- The sole positive zero through 15 lies strictly between 14.04 and 14.6. -/
theorem first_ordinate_bracket {ρ : ℂ} (hρ : ρ ∈ cutoff 15) :
    351 / 25 < ρ.im ∧ ρ.im < 73 / 5 := by
  refine ⟨?_, first_lt_73_div_5 hρ⟩
  by_contra! hle
  obtain ⟨r, hr, _⟩ := unique_first_ordinate
  have hall (w : ℂ) (hw : w ∈ cutoff 15) : w.im ≤ 351 / 25 := by
    have he : w = ρ :=
      (Finset.mem_singleton.mp (hr ▸ hw)).trans (Finset.mem_singleton.mp (hr ▸ hρ)).symm
    rw [he]
    exact hle
  have hs := evenGrid_separated (s := 12) (by decide) 9
  have h := first_ordinate_prime_budget (n := 8) hs le_rfl hall
  rw [← dividedDifference_xi_eq_prime (n := 8) hs, count_through_fifteen_eq_one] at h
  change _ ≤ evenDifference 12 8 at h
  norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid] at h
  linarith only [h, even_grid_reading_bounds.1]

/-- All four-line count bounds use the improved ordinate of the same first zero. -/
private theorem four_line_count (T : ℝ) (hT : 15 ≤ T) :
    2 * (((Zeta23.Ncount 0 T : ℝ) - 1) * (1 / denominatorProduct (evenGrid 16) 4 (1 / 2) T) +
      1 / denominatorProduct (evenGrid 16) 4 0 (73 / 5)) < 32728 / 10^15 := by
  have hs := evenGrid_separated (s := 16) (by decide) 4
  have h := first_ordinate_prime_budget (n := 3) hs hT (fun _ hw => (first_lt_73_div_5 hw).le)
  rw [← dividedDifference_xi_eq_prime (n := 3) hs] at h
  exact h.trans_lt even_grid_reading_bounds.2.2

/-- At most two positive occurrences, counted with analytic multiplicity, through 20.14. -/
theorem count_le_two_through_1007_div_50 : Zeta23.Ncount 0 (1007 / 50) ≤ 2 := by
  have h := four_line_count (1007 / 50) (by norm_num)
  norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid] at h
  by_contra! hn
  have hh : (3 : ℝ) ≤ (Zeta23.Ncount 0 (1007 / 50) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ Zeta23.Ncount 0 (1007 / 50))
  linarith only [h, hh]

/-- Both signs are covered, with the analytic multiplicity of each actual zero. -/
theorem simple_critical_through_1007_div_50 (ρ : ActualZero) (hρ : |(ρ : ℂ).im| ≤ 1007 / 50) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 :=
  simple_on_line_of_abs_im_le_of_count_le_two (by norm_num)
    (by rw [count_through_fifteen_eq_one]; decide) count_le_two_through_1007_div_50 ρ hρ

/--
info: 'RiemannResearch.Analysis.XiEvenGridZeroWindow.first_ordinate_bracket' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_ordinate_bracket

/--
info: 'RiemannResearch.Analysis.XiEvenGridZeroWindow.simple_critical_through_1007_div_50' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simple_critical_through_1007_div_50

theorem first_lt_359_div_25 {ρ : ℂ} (hρ : ρ ∈ cutoff 15) : ρ.im < 359 / 25 := by
  have hs := evenGrid_separated (s := 12) (by decide) 13
  obtain ⟨z, hz⟩ := exists_zero_below_of_moment_ratio (n := 11) hs
    (T := 359 / 25) (C := 916381 / 625) (by norm_num) (by norm_num) (by norm_num [evenGrid])
    thirteen_node_ratio
  have hne : (cutoff |(z : ℂ).im|).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    (lt_irrefl _ (abs_im_gt_of_cutoff_empty he z))
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hzero, hpos, hu⟩ := mem_cutoff.mp hw
  have hw' : w.im < 359 / 25 := hu.trans_lt hz
  have hw15 : w ∈ cutoff 15 := mem_cutoff.mpr ⟨hzero, hpos, by linarith only [hw']⟩
  obtain ⟨r, hr, _⟩ := unique_first_ordinate
  rw [hr, Finset.mem_singleton] at hw15 hρ
  simpa only [hw15.trans hρ.symm] using hw'

/-- Seven lines with the refined first ordinate. -/
private theorem seven_line_count (T : ℝ) (hT : 15 ≤ T) :
    2 * (((Zeta23.Ncount 0 T : ℝ) - 1) * (1 / denominatorProduct (evenGrid 22) 7 (1 / 2) T) +
      1 / denominatorProduct (evenGrid 22) 7 0 (359 / 25)) < 3815 / 10^24 := by
  have hs := evenGrid_separated (s := 22) (by decide) 7
  have h := first_ordinate_prime_budget (n := 6) hs hT (fun _ hw => (first_lt_359_div_25 hw).le)
  rw [← dividedDifference_xi_eq_prime (n := 6) hs] at h
  exact h.trans_lt seven_node_count_bound

/-- At most two positive occurrences, counted with analytic multiplicity, through 20.86. -/
theorem count_le_two_through_2086_div_100 : Zeta23.Ncount 0 (2086 / 100) ≤ 2 := by
  have h := seven_line_count (2086 / 100) (by norm_num)
  norm_num [denominatorProduct, Finset.prod_range_succ, evenGrid] at h
  by_contra! hn
  have hh : (3 : ℝ) ≤ (Zeta23.Ncount 0 (2086 / 100) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ Zeta23.Ncount 0 (2086 / 100))
  linarith only [h, hh]

/-- Both signs are covered, with the analytic multiplicity of each actual zero. -/
theorem simple_critical_through_2086_div_100 (ρ : ActualZero) (hρ : |(ρ : ℂ).im| ≤ 2086 / 100) :
    zeroMult (ρ : ℂ) = 1 ∧ (ρ : ℂ).re = 1 / 2 :=
  simple_on_line_of_abs_im_le_of_count_le_two (by norm_num)
    (by rw [count_through_fifteen_eq_one]; decide) count_le_two_through_2086_div_100 ρ hρ

#print axioms simple_critical_through_2086_div_100

end RiemannResearch.Analysis.XiEvenGridZeroWindow
