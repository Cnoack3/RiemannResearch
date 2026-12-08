/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FixedZeroContourPassage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Even moments of the signed contour at a fixed ordinate

The [Proof Desk](https://riemann-research-desk.dreamymeter1.chatgpt.site/)
records the quadratic horizontal defect of a fixed ordinate. Keeping the
common phase gives an exact expansion through any even order, with a signed
remainder controlled by the positive cosh series at the comparison frequency.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.FixedZeroContourPassage
open ActualZeroOrdinate

/-- The factorial-normalized even moment of the entire ordinate fiber. -/
def fiberMoment (k : ℕ) (t : ℝ) : ℝ :=
  ∑ z ∈ fiber t, (zeroMult z : ℝ) * Real.coshTaylorTerm (z.re - 1 / 2) k

/-- The exact remaining horizontal cosh mass after the first `J` even terms. -/
def fiberRemainder (J : ℕ) (u t : ℝ) : ℝ :=
  ∑ z ∈ fiber t, (zeroMult z : ℝ) * Real.coshTaylorRemainder J (u * (z.re - 1 / 2))

theorem fiberMoment_one (t : ℝ) : fiberMoment 1 t = energy t / 2 := by
  rw [fiberMoment, energy, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  norm_num [mass, Real.coshTaylorTerm, Nat.factorial]
  ring

/-- The complete tail is nonnegative and scales with the first omitted even power. -/
theorem fiberRemainder_bounds (J : ℕ) (t : ℝ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 ≤ fiberRemainder J u t ∧
      fiberRemainder J u t ≤ u ^ (2 * (J + 1)) * fiberRemainder J 1 t := by
  constructor
  · exact Finset.sum_nonneg (fun z _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.coshTaylorRemainder_nonneg _ _))
  · simp only [fiberRemainder, one_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    calc
      _ ≤ (zeroMult z : ℝ) * (u ^ (2 * (J + 1)) *
          Real.coshTaylorRemainder J (z.re - 1 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.coshTaylorRemainder_mul_le _ _ _ h0 h1)
          (Nat.cast_nonneg _)
      _ = _ := by ring

/-- Exact phase-weighted even expansion on the actual isolated ordinate. -/
theorem eventually_stripResidual_even_expansion (ρ : ℂ) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, stripResidual n ρ.im = Real.cos (width n * ρ.im) *
      ((∑ k ∈ Finset.range J, width n ^ (2 * (k + 1)) * fiberMoment (k + 1) ρ.im) +
        fiberRemainder J (width n) ρ.im) := by
  filter_upwards [eventually_window_eq_fiber ρ.im] with n hn
  let u := width n
  have hu : u ≠ 0 := by dsimp [u, width]; positivity
  rw [stripResidual_eq n ρ, difference_eq_window, hn]
  change u ^ 2 / 2 * (∑ z ∈ fiber ρ.im, term u z) = _
  rw [Finset.mul_sum]
  calc
    _ = ∑ z ∈ fiber ρ.im, Real.cos (u * ρ.im) * ((zeroMult z : ℝ) *
        (Real.cosh (u * (z.re - 1 / 2)) - 1)) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [term, (Finset.mem_filter.mp hz).2]
      field_simp [hu]
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [fiberMoment, fiberRemainder, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [Real.cosh_eq_one_add_head_add_remainder J, add_assoc, add_sub_cancel_left,
        mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [Real.coshTaylorTerm, mul_pow]
      ring

/-- A deterministic error of order `2(J+1)` before quadratic amplification. -/
theorem eventually_stripResidual_even_error (ρ : ℂ) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      |stripResidual n ρ.im - Real.cos (width n * ρ.im) *
        (∑ k ∈ Finset.range J, width n ^ (2 * (k + 1)) * fiberMoment (k + 1) ρ.im)| ≤
        width n ^ (2 * (J + 1)) * fiberRemainder J 1 ρ.im := by
  filter_upwards [eventually_stripResidual_even_expansion ρ J] with n hn
  have h0 : 0 ≤ width n := by unfold width; positivity
  have h1 : width n ≤ 1 := by
    unfold width
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨hrem, hbound⟩ := fiberRemainder_bounds J ρ.im h0 h1
  rw [hn, mul_add, add_sub_cancel_left, abs_mul, abs_of_nonneg hrem]
  exact (mul_le_of_le_one_left hrem
    (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)).trans hbound

/-- The quartic coefficient is a fourth horizontal moment with the exact factor 1/24. -/
theorem fiberMoment_two (t : ℝ) :
    fiberMoment 2 t = (∑ z ∈ fiber t, (zeroMult z : ℝ) * (z.re - 1 / 2) ^ 4) / 24 := by
  rw [fiberMoment, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  norm_num [Real.coshTaylorTerm, Nat.factorial]
  ring

end RiemannResearch.Analysis.FixedZeroContourPassage
