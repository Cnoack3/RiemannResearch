import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite-clock row update for prime-phase Brownian passage

The Prime Phases and Airy Sheet atlas shows row-by-row last passage on a time grid.
An incoming profile already contains the best value on the preceding rows. An entry
at tick `i` then gains the new row's path increment from `i` to the exit tick `j`.
This module proves the grid recurrence computes exactly this finite optimization.
It makes no Brownian continuity, coupling or mesh-limit assertion. For the
continuous switching-time model, see PrimePhaseDirectedPassage and
Dauvergne–Ortmann–Virág, *The directed landscape*, §1 (https://arxiv.org/abs/1812.00309).
-/

noncomputable section
namespace RiemannResearch.Analysis.PrimePhasePassage

/-- Output profile of one row, with all mesh clocks available for entry. -/
def gridRow (incoming w : ℕ → ℝ) : ℕ → ℝ
  | 0 => incoming 0
  | j+1 => max (incoming (j+1)) (gridRow incoming w j + (w (j+1) - w j))

/-- No entry clock can exceed the one-pass recurrence. -/
theorem gridRow_entry_le (incoming w : ℕ → ℝ) (j : ℕ) :
    ∀ i ≤ j, incoming i + (w j - w i) ≤ gridRow incoming w j := by
  induction j with
  | zero =>
      intro i hi
      have he : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      simp [gridRow]
  | succ j ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h | h
      · have hprev := ih i (Nat.le_of_lt_succ h)
        have hstay := le_max_right (incoming (j+1)) (gridRow incoming w j + (w (j+1)-w j))
        rw [gridRow]
        linarith
      · subst i
        simp only [sub_self, add_zero, gridRow]
        exact le_max_left _ _

/-- An entry clock attaining the recurrence always exists, including at ties. -/
theorem gridRow_attained (incoming w : ℕ → ℝ) (j : ℕ) :
    ∃ i ≤ j, gridRow incoming w j = incoming i + (w j - w i) := by
  induction j with
  | zero => exact ⟨0, le_rfl, by simp [gridRow]⟩
  | succ j ih =>
      rcases le_total (incoming (j+1)) (gridRow incoming w j + (w (j+1) - w j)) with h | h
      · obtain ⟨i, hi, he⟩ := ih
        refine ⟨i, Nat.le_trans hi (Nat.le_succ j), ?_⟩
        rw [gridRow, max_eq_right h, he]
        ring
      · refine ⟨j+1, le_rfl, ?_⟩
        rw [gridRow, max_eq_left h]
        simp

/-- Exact variational characterization of the row update. -/
theorem gridRow_isGreatest (incoming w : ℕ → ℝ) (j : ℕ) :
    IsGreatest {r : ℝ | ∃ i ≤ j, r = incoming i + (w j - w i)} (gridRow incoming w j) := by
  refine ⟨gridRow_attained incoming w j, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact gridRow_entry_le incoming w j i hi

#print axioms gridRow_isGreatest

end RiemannResearch.Analysis.PrimePhasePassage
