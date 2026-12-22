/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinThetaGram
import RiemannResearch.Analysis.PrimeOrdinatePhaseGram
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Anchoring a shifted theta row at a prime ordinate column

The unmasked columns and weights are those of Anchored Pair Statistics,
https://anchored-gue-pair-statistics.dreamymeter1.chatgpt.site/#prime-ordinate-kernel
and PrimeOrdinatePhaseGram. Transport acts on phases alone. The arithmetic
mask is still evaluated at the upper endpoint p+2. Equal anchors recover
a positive weighted sum precisely when the mixed Gram deficit is positive.
-/

noncomputable section

namespace RiemannResearch.Analysis.TwinThetaOrdinateGram

open Finset TwinThetaGram PrimeOrdinatePhaseGram

/-- Transport the phase of p+2 back to the log coordinate of p. -/
def transport (p : ℕ) (b : ℝ) : ℂ := star (column (p + 2) b) * column p b

theorem transport_unit (p : ℕ) (b : ℝ) : ‖transport p b‖ = 1 := by
  simp [transport, norm_mul, column, ZeroOrdinate.phase_norm]

theorem transported_pair (p : ℕ) (a b : ℝ) :
    star (column p a) * (transport p b * column (p + 2) b) = column p (b - a) := by
  have h : star (column (p + 2) b) * column (p + 2) b = 1 := by
    rw [column_pair, sub_self, column, ZeroOrdinate.phase_zero]
  rw [transport, mul_right_comm (star (column (p + 2) b)), h, one_mul, column_pair]

def rowWeight (T : ℝ) (p : ℕ) : ℝ := Real.log p / (p : ℝ) / Real.log T

/-- The row mask may include an arbitrary finite window. The cutoff and
the two physical anchors are independent. -/
def anchored (s : Finset ℕ) (v : ℕ → ℝ) (T a b : ℝ) : ℂ :=
  ∑ p ∈ s.filter Nat.Prime, (rowWeight T p : ℂ) * (v p : ℂ) *
    (star (column p a) * (transport p b * column (p + 2) b))

/-- Retain the exact complementary Gram entry at the same two ordinates. -/
theorem anchored_split (v : ℕ → ℝ) (T a b : ℝ) :
    anchored (range (⌊T⌋₊ + 1)) v T a b +
      anchored (range (⌊T⌋₊ + 1)) (fun p => 1 - v p) T a b =
        PrimeOrdinatePhaseGram.gram T a b := by
  unfold anchored PrimeOrdinatePhaseGram.gram
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [transported_pair, column_pair, rowWeight]
  push_cast
  ring

/-- Move the prime cutoff by one with fixed T, so that the normalization
does not change. This is a jump in the row cutoff, not in the ordinate. -/
def jump (p : ℕ) (T a b : ℝ) : ℂ :=
  anchored (range (p + 1)) (fun _ => 1) T a b -
    anchored (range p) (fun _ => 1) T a b

theorem jump_eq (p : ℕ) (T a b : ℝ) :
    jump p T a b = if p.Prime then (rowWeight T p : ℂ) * column p (b - a) else 0 := by
  unfold jump anchored
  rw [sum_filter, sum_filter, sum_range_succ, add_sub_cancel_left]
  simp only [Complex.ofReal_one, mul_one, transported_pair]

theorem jump_ne_zero (p : ℕ) {T : ℝ} (hT : 1 < T) (a b : ℝ) :
    jump p T a b ≠ 0 ↔ p.Prime := by
  rw [jump_eq]
  by_cases hp : p.Prime
  · rw [if_pos hp]
    refine iff_of_true ?_ hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hw : 0 < rowWeight T p :=
      div_pos (div_pos (Real.log_pos h1) (zero_lt_one.trans h1)) (Real.log_pos hT)
    have hz : column p (b - a) ≠ 0 := by
      rw [← norm_ne_zero_iff, column, ZeroOrdinate.phase_norm]
      exact one_ne_zero
    exact mul_ne_zero (by exact_mod_cast hw.ne') hz
  · simp [hp]

/-- The exact two-jump test applies to all ordinary twins, without the
progression or inert restriction, at any two physical anchors. -/
theorem adjacent_jumps (p : ℕ) {T : ℝ} (hT : 1 < T) (a b : ℝ) :
    star (jump p T a b) * jump (p + 2) T a b ≠ 0 ↔ p.Prime ∧ (p + 2).Prime := by
  simp only [ne_eq, mul_eq_zero, star_eq_zero, not_or]
  exact and_congr (jump_ne_zero p hT a b) (jump_ne_zero (p + 2) hT a b)

variable (d : ℕ) [Fact d.Prime]

open scoped Classical in
theorem anchored_diagonal (s : Finset ℕ) (T a : ℝ) :
    anchored s (rightRow d) T a a =
      ((∑ p ∈ s.filter (hit d), rowWeight T p : ℝ) : ℂ) := by
  rw [anchored, sum_filter, sum_filter, Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [transported_pair, sub_self, column, ZeroOrdinate.phase_zero]
  by_cases hp : p.Prime
  · simp only [if_pos hp, hit, and_iff_right hp, rightRow, curvature_eq,
      weight_test d (show 1 < p + 2 by omega)]
    split <;> simp_all
  · simp [hp, hit]

/-- No distinctness, spacing or simplicity hypothesis on the anchor. -/
theorem anchored_pos_iff (s : Finset ℕ) {T : ℝ} (hT : 1 < T) (a : ℝ) :
    0 < (anchored s (rightRow d) T a a).re ↔ 0 < gap d s := by
  classical
  rw [anchored_diagonal, Complex.ofReal_re, strict_iff, ← Finset.filter_nonempty_iff]
  constructor
  · intro h
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, sum_empty] at h
    exact (lt_irrefl _ h)
  · intro h
    refine Finset.sum_pos (fun p hp => ?_) h
    have hpr : p.Prime := (mem_filter.mp hp).2.1
    have h1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    exact div_pos (div_pos (Real.log_pos h1) (zero_lt_one.trans h1)) (Real.log_pos hT)

/-- An unbounded sequence of positive anchored readings suffices. -/
theorem twins_of_anchored
    (h : ∀ N : ℕ, ∃ X ≥ N, ∃ T : ℝ, 1 < T ∧ ∃ a : ℝ,
      0 < (anchored (Ioc X (2 * X)) (rightRow d) T a a).re) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply twins_of_gap d
  intro N
  obtain ⟨X, hX, T, hT, a, ha⟩ := h N
  exact ⟨X, hX, (anchored_pos_iff d _ hT a).mp ha⟩

#print axioms adjacent_jumps
#print axioms anchored_split
#print axioms anchored_pos_iff
#print axioms twins_of_anchored

end RiemannResearch.Analysis.TwinThetaOrdinateGram
