import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Finite error bounds for dropping a nonnegative Mellin window tail. -/

namespace RiemannResearch.Analysis.TwinMellinWindow

open scoped BigOperators

theorem isolated_drop_tail {s : Finset ℕ} {a : ℕ → ℝ} {A t : ℝ}
    (hA : 0 ≤ A) (hpos : ∀ j ∈ s, 0 ≤ a j) (ht : ∑ j ∈ s, a j ≤ t) :
    A*(1-t) ≤ A - A*(∑ j ∈ s, a j) ∧ A - A*(∑ j ∈ s, a j) ≤ A := by
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left ht hA]
  · exact sub_le_self _ (mul_nonneg hA (Finset.sum_nonneg hpos))

/--
info: 'RiemannResearch.Analysis.TwinMellinWindow.isolated_drop_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isolated_drop_tail

#print axioms isolated_drop_tail

end RiemannResearch.Analysis.TwinMellinWindow
