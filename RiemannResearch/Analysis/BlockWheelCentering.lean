import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # Finite conditional centering on block and wheel cells

Source: user research program, PO-05 paper-295. The normalization
identity of a cell mean cancels the singleton centered term against
arbitrary cell-constant coefficients. This is only a finite identity;
it does not assert cancellation of higher mixed prime interactions.
-/

open scoped BigOperators

namespace RiemannResearch.Analysis.BlockWheelCentering

/-- Exact weighted centering against a cell-constant test. No positivity
or nonzero total weight is needed once the normalization is given. -/
theorem weighted_centered_sum {ι : Type*} (s : Finset ι) (w g : ι → ℝ)
    (m c : ℝ) (hm : (∑ i ∈ s, w i * g i) = m * (∑ i ∈ s, w i)) :
    (∑ i ∈ s, w i * (g i - m) * c) = 0 := by
  calc
    _ = (∑ i ∈ s, (w i * g i - m * w i)) * c := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm, sub_self, zero_mul]

/-- The cellwise cancellation survives summation over any finite family
of cells, allowing a different constant test and mean on each cell. -/
theorem weighted_cells_centered_sum {κ ι : Type*} (K : Finset κ)
    (s : κ → Finset ι) (w g : κ → ι → ℝ) (m c : κ → ℝ)
    (hm : ∀ k ∈ K, (∑ i ∈ s k, w k i * g k i) = m k * (∑ i ∈ s k, w k i)) :
    (∑ k ∈ K, ∑ i ∈ s k, w k i * (g k i - m k) * c k) = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  exact weighted_centered_sum (s k) (w k) (g k) (m k) (c k) (hm k hk)

/--
info: 'RiemannResearch.Analysis.BlockWheelCentering.weighted_centered_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_centered_sum

/--
info: 'RiemannResearch.Analysis.BlockWheelCentering.weighted_cells_centered_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weighted_cells_centered_sum

end RiemannResearch.Analysis.BlockWheelCentering
