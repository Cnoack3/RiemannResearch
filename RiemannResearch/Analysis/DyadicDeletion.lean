import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Finite signed deletion deficits

Source: private Prime Pair Correlation notebook kpz-hour-20261223-16,
Mixed Research Program TP-05 paper-387. The finite signed deficit
identity supports a dyadic lag-two marked comparison. It supplies no
independent bound on actual prime pairs or ordinate statistics.
-/

open scoped BigOperators

namespace RiemannResearch.Analysis.DyadicDeletion

/-- Exact absolute discrepancy as signed discrepancy plus twice the
negative part, with no discarded summands. -/
theorem deficit_identity (s : Finset ℤ) (b m : ℤ → ℝ) :
    (∑ j ∈ s, |b j - m j|) =
      (∑ j ∈ s, (b j - m j)) +
        2 * ∑ j ∈ s, max (m j - b j) 0 := by
  have hp (j : ℤ) : |b j - m j| = b j - m j + 2 * max (m j - b j) 0 := by
    rcases le_total (m j) (b j) with h₁ | h₁
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁), max_eq_right (sub_nonpos.mpr h₁)] <;> ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h₁), max_eq_left (sub_nonneg.mpr h₁)] <;> ring
  simp_rw [hp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- A signed upper budget and the negative part control the total
absolute discrepancy. -/
theorem deficit_bound (s : Finset ℤ) (b m : ℤ → ℝ) (e : ℝ)
    (h : ∑ j ∈ s, (b j - m j) ≤ e) :
    ∑ j ∈ s, |b j - m j| ≤ e + 2 * ∑ j ∈ s, max (m j - b j) 0 := by
  rw [deficit_identity]
  exact add_le_add h le_rfl

/--
info: 'RiemannResearch.Analysis.DyadicDeletion.deficit_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deficit_identity

/--
info: 'RiemannResearch.Analysis.DyadicDeletion.deficit_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deficit_bound

/-- Exact two-harmonic coefficient defect after clearing radicals.
Source: user-provided finite polynomial identity, TP-05 paper-480.
No prime or ordinate input is used in this identity. -/
theorem two_mode_defect (a b c : ℝ) :
    (-a^2+b*c)+(a^2-b^2)/4-(a^2+b*c)/2+(a^2-c^2)/4 =
      -a^2-(b-c)^2/4 := by ring

/-- info: 'RiemannResearch.Analysis.DyadicDeletion.two_mode_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_mode_defect

end RiemannResearch.Analysis.DyadicDeletion
