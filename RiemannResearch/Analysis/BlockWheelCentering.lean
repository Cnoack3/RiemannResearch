import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.PeriodicWeightedMean
import Lean.Elab.Tactic.Omega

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


/-- Prefix calibration error for signed weighted blocks. Source: PO-05 paper-398. -/
def blockPrefixError (H E : ℕ → ℝ) (n : ℕ) : ℝ := PeriodicWeightedMean.partialSum (fun i => H i * E i) n
theorem block_calibration_identity (H E u : ℕ → ℝ) (M : ℕ) :
    (∑ i ∈ Finset.range (M+1), (H i*E i)*u i) = blockPrefixError H E (M+1)*u M + ∑ i ∈ Finset.range M, blockPrefixError H E (i+1)*(u i-u (i+1)) := by
  calc
    _ = blockPrefixError H E (M+1)*u (M+1) + ∑ i ∈ Finset.range (M+1), blockPrefixError H E (i+1)*(u i-u (i+1)) := by exact PeriodicWeightedMean.abel_identity (fun i => H i*E i) u (M+1)
    _ = _ := by rw [Finset.sum_range_succ]; ring
theorem block_calibration_bound (H E u : ℕ → ℝ) (M : ℕ) (B : ℝ)
    (hprefix : ∀ k ≤ M+1, |blockPrefixError H E k| ≤ B)
    (huM : 0 ≤ u M) (hdec : ∀ i < M, u (i+1) ≤ u i) :
    |∑ i ∈ Finset.range (M+1), (H i*E i)*u i| ≤ B*u 0 := by
  let w : ℕ → ℝ := fun i => u (min i M)
  have hw (i : ℕ) (hi : i < M+1) : w i = u i := by
    simp [w, min_eq_left (by omega : i ≤ M)]
  have hwn : 0 ≤ w (M+1) := by
    simpa [w, min_eq_right (Nat.le_succ M)] using huM
  have hwdec : ∀ i < M+1, w (i+1) ≤ w i := by
    intro i hi
    by_cases h : i < M
    · rw [hw i hi, hw (i+1) (by omega)]
      exact hdec i h
    · have e : i = M := by omega
      subst i
      simp [w, min_eq_right (Nat.le_succ M)]
  have hsum : (∑ i ∈ Finset.range (M+1), (H i*E i)*u i) = ∑ i ∈ Finset.range (M+1), (H i*E i)*w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hw i (Finset.mem_range.mp hi)]
  have hb := PeriodicWeightedMean.abel_bound (fun i => H i*E i) w (M+1) B hprefix hwn hwdec
  rw [hsum, ← hw 0 (Nat.zero_lt_succ M)]
  exact hb

/-- info: 'RiemannResearch.Analysis.BlockWheelCentering.block_calibration_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_calibration_identity

/-- info: 'RiemannResearch.Analysis.BlockWheelCentering.block_calibration_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_calibration_bound

end RiemannResearch.Analysis.BlockWheelCentering
