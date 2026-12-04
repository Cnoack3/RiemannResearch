/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomeryLocalMass
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Tails of a uniformly bounded Cauchy row

Source: user-provided unit-interval argument, December 3, 2026.
Each of the two unit shells contributes at most its occurrence count times
the left-endpoint weight. A telescoping upper bound sums these shells.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.MontgomeryLocalMass
open MontgomeryPoisson

private theorem one_le_scaled_cauchyWeight {u : ℝ} (hu : |u| ≤ 1) :
    1 ≤ (5 / 4 : ℝ) * cauchyWeight u := by
  have h := mul_self_le_mul_self (abs_nonneg u) hu
  rw [← sq, sq_abs] at h
  rw [cauchyWeight, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 4 + u ^ 2)]
  linarith only [h]

/-- The count is over indices, so repeated locations contribute separately. -/
theorem unit_interval_count_of_cauchy_rows {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {L : ℝ} (hrow : ∀ z, (∑ j, cauchyWeight (z - t j)) ≤ L) (a : ℝ) :
    ((Finset.univ.filter (fun j => a ≤ t j ∧ t j ≤ a + 1)).card : ℝ) ≤ 5 * L / 4 := by
  classical
  have hcount : ((Finset.univ.filter (fun j => a ≤ t j ∧ t j ≤ a + 1)).card : ℝ) =
      ∑ j, if a ≤ t j ∧ t j ≤ a + 1 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hcount]
  calc
    _ ≤ ∑ j, (5 / 4 : ℝ) * cauchyWeight (a - t j) := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs with h
      · exact one_le_scaled_cauchyWeight (abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩)
      · exact mul_nonneg (by norm_num) (cauchyWeight_nonneg _)
    _ ≤ (5 / 4 : ℝ) * L := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow a) (by norm_num)
    _ = _ := by ring

private theorem cauchy_shell_le {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {L : ℝ} (hrow : ∀ z, (∑ j, cauchyWeight (z - t j)) ≤ L) (y : ℝ)
    {a : ℝ} (ha : 1 ≤ a) :
    (∑ j, if a < |y - t j| ∧ |y - t j| ≤ a + 1 then cauchyWeight (y - t j) else 0) ≤
      20 * L * (1 / a - 1 / (a + 1)) := by
  have ha0 : 0 < a := by linarith
  have rect (j : ι) : (if a < |y - t j| ∧ |y - t j| ≤ a + 1 then cauchyWeight (y - t j) else 0) ≤
      (4 / a ^ 2) * (5 / 4) * (cauchyWeight (y - a - t j) + cauchyWeight (y + a - t j)) := by
    have hp := cauchyWeight_nonneg (y - a - t j)
    have hm := cauchyWeight_nonneg (y + a - t j)
    split_ifs with hs
    · have hd2 := mul_self_le_mul_self ha0.le hs.1.le
      rw [← sq, ← sq, sq_abs] at hd2
      have hw : cauchyWeight (y - t j) ≤ 4 / a ^ 2 := by
        unfold cauchyWeight
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith only [hd2]
      have hnear : 1 ≤ (5 / 4 : ℝ) * (cauchyWeight (y - a - t j) + cauchyWeight (y + a - t j)) := by
        rcases le_or_gt 0 (y - t j) with h | h
        · rw [abs_of_nonneg h] at hs
          have hh := one_le_scaled_cauchyWeight (u := y - a - t j)
            (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          linarith only [hh, hm]
        · rw [abs_of_neg h] at hs
          have hh := one_le_scaled_cauchyWeight (u := y + a - t j)
            (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
          linarith only [hh, hp]
      have hh := mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ 4 / a ^ 2)
      exact hw.trans (by simpa only [mul_one, mul_assoc] using hh)
    · positivity
  have hrows := add_le_add (hrow (y - a)) (hrow (y + a))
  have hL : 0 ≤ L := (Finset.sum_nonneg (fun j _ => cauchyWeight_nonneg _)).trans (hrow y)
  have hdiff : 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) := by
    field_simp [ha0.ne', (by positivity : 0 < a + 1).ne']
    ring
  have hfrac : 10 / a ^ 2 ≤ 20 * (1 / a - 1 / (a + 1)) := by
    rw [hdiff, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg ha0.le (sub_nonneg.mpr ha)]
  calc
    _ ≤ _ := Finset.sum_le_sum fun j _ => rect j
    _ = (4 / a ^ 2) * (5 / 4) * ((∑ j, cauchyWeight (y - a - t j)) +
        (∑ j, cauchyWeight (y + a - t j))) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (4 / a ^ 2) * (5 / 4) * (L + L) := mul_le_mul_of_nonneg_left hrows (by positivity)
    _ = (10 / a ^ 2) * L := by ring
    _ ≤ (20 * (1 / a - 1 / (a + 1))) * L := mul_le_mul_of_nonneg_right hfrac hL
    _ = _ := by ring

/-- Uniform weighted tail, with the complete row available also for small cutoffs.
Source: user-provided unit-shell argument, December 3, 2026. -/
theorem cauchy_row_tail_le {ι : Type*} [Fintype ι] (t : ι → ℝ) {L : ℝ}
    (hrow : ∀ z, (∑ j, cauchyWeight (z - t j)) ≤ L) (y : ℝ) {D : ℝ} (hD : 0 < D) :
    (∑ j, if D < |y - t j| then cauchyWeight (y - t j) else 0) ≤ min L (20 * L / D) := by
  classical
  have full : (∑ j, if D < |y - t j| then cauchyWeight (y - t j) else 0) ≤ L := by
    apply le_trans _ (hrow y)
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> first | exact le_rfl | exact cauchyWeight_nonneg _
  have hL : 0 ≤ L := (Finset.sum_nonneg (fun j _ => cauchyWeight_nonneg _)).trans (hrow y)
  refine le_min full ?_
  by_cases hd : 1 ≤ D
  · let mass (b : ℝ) := ∑ j, if D < |y - t j| ∧ |y - t j| ≤ b then cauchyWeight (y - t j) else 0
    have caps (n : ℕ) : mass (D + n) ≤ 20 * L * (1 / D - 1 / (D + n)) := by
      induction n with
      | zero =>
        have he (j : ι) : ¬(D < |y - t j| ∧ |y - t j| ≤ D) := fun h => h.1.not_ge h.2
        simp [mass, he]
      | succ n ih =>
        let a := D + (n : ℝ)
        have hDa : D ≤ a := le_add_of_nonneg_right (Nat.cast_nonneg n)
        have hs := cauchy_shell_le t hrow y (hd.trans hDa)
        have he : mass (a + 1) = mass a +
            ∑ j, if a < |y - t j| ∧ |y - t j| ≤ a + 1 then cauchyWeight (y - t j) else 0 := by
          unfold mass
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rcases le_or_gt |y - t j| D with h | h
          · simp [not_lt.mpr h, not_lt.mpr (h.trans hDa)]
          · rcases le_or_gt |y - t j| a with ha | ha
            · simp [h, ha, ha.trans (by linarith : a ≤ a + 1), not_lt.mpr ha]
            · simp [h, ha, not_le.mpr ha]
        change mass a ≤ 20 * L * (1 / D - 1 / a) at ih
        rw [Nat.cast_succ, ← add_assoc]
        change mass (a + 1) ≤ _
        rw [he]
        exact (add_le_add ih hs).trans_eq (by dsimp [a]; ring)
    obtain ⟨n, hn⟩ := exists_nat_gt (∑ j, |y - t j|)
    have hall (j : ι) : |y - t j| ≤ D + n := by
      have h := Finset.single_le_sum (f := fun k : ι => |y - t k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ j)
      linarith only [h, hn, hD]
    have he : mass (D + n) = ∑ j, if D < |y - t j| then cauchyWeight (y - t j) else 0 := by
      simp [mass, hall]
    rw [← he]
    apply (caps n).trans
    have hpos : 0 ≤ 20 * L * (1 / (D + n)) := by positivity
    calc
      _ = 20 * L / D - 20 * L * (1 / (D + n)) := by ring
      _ ≤ _ := sub_le_self _ hpos
  · apply full.trans
    apply (le_div_iff₀ hD).mpr
    have h := mul_le_mul_of_nonneg_left (le_of_not_ge hd) hL
    linarith only [h, hL]

/--
info: 'RiemannResearch.Analysis.MontgomeryLocalMass.cauchy_row_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_row_tail_le

end RiemannResearch.Analysis.MontgomeryLocalMass
