/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeContourCells
import RiemannResearch.Analysis.LandauPrimeCountingWindow

/-!
# Total variation of a single fixed-prime Mellin prefix

The observed increments are inclusive one-sided limits of complete signed prime
rectangles. Their finite variation recovers the count plus the unnormalized
horizontal cosh mass, to second order in the mesh, on any monotone partition.
The zero-frequency count and the partition itself give an explicit error bound.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeContourVariation

open ActualZeroOrdinate ActualZeroCoshMass PrimeContourCells PrimeCountingWindow ZeroOrdinate

/-- Total reflected amplitude, with every analytic multiplicity. -/
def amplitudeMass (T u : ℝ) : ℝ := ∑ ρ ∈ cutoff T, markWeight u ρ

theorem amplitudeMass_eq (T u : ℝ) :
    amplitudeMass T u = (Ncount 0 T : ℝ) + coshMass T u := by
  rw [← realSum_one, amplitudeMass, coshMass, realSum, realSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  simp only [markWeight, coshDefect]
  ring

theorem amplitudeMass_le_count (T u : ℝ) :
    amplitudeMass T u ≤ Real.cosh (|u| / 2) * (Ncount 0 T : ℝ) := by
  have h := coshMass_le_horizontalEnergy_sharp T u
  have hg : 0 ≤ 4 * (Real.cosh (|u| / 2) - 1) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_cosh _))
  have hc := mul_le_mul_of_nonneg_left (horizontalEnergy_le_count T) hg
  rw [amplitudeMass_eq]
  nlinarith only [h, hc]

theorem cellMass_eq_sub {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    cellMass a b u = amplitudeMass b u - amplitudeMass a u :=
  eq_sub_of_add_eq (Finset.sum_sdiff (f := markWeight u) (cutoff_subset_of_le hab))

/-- Sample the real part in the phase frame of each cell's midpoint. -/
def meshProjection (A : ℝ) (e : ℕ → ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (phase u (-((e j + e (j + 1)) / 2)) *
    (markedPrimePrefix A (e (j + 1)) u - markedPrimePrefix A (e j) u)).re

/-- Sum of the norms of the observed complex increments. -/
def meshVariation (A : ℝ) (e : ℕ → ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, ‖markedPrimePrefix A (e (j + 1)) u - markedPrimePrefix A (e j) u‖

theorem projection_le_variation (A : ℝ) (e : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    meshProjection A e m u ≤ meshVariation A e m u := by
  apply Finset.sum_le_sum
  intro j _
  simpa [norm_mul] using Complex.re_le_norm (phase u (-((e j + e (j + 1)) / 2)) *
    (markedPrimePrefix A (e (j + 1)) u - markedPrimePrefix A (e j) u))

theorem sum_cellMass (e : ℕ → ℝ) (he : Monotone e) (m : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range m, cellMass (e j) (e (j + 1)) u =
      amplitudeMass (e m) u - amplitudeMass (e 0) u := by
  simp_rw [cellMass_eq_sub (he (Nat.le_succ _))]
  exact Finset.sum_range_sub (fun j => amplitudeMass (e j) u) m

/-- Finite mesh bounds valid even when an internal or terminal endpoint is a zero. -/
theorem mesh_bounds {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (e : ℕ → ℝ) (he : Monotone e) (hstart : e 0 = A) (m : ℕ) {h : ℝ}
    (hw : ∀ j < m, e (j + 1) - e j ≤ 2 * h) (u : ℝ) :
    meshVariation A e m u ≤ amplitudeMass (e m) u ∧
      amplitudeMass (e m) u - meshProjection A e m u ≤
        amplitudeMass (e m) u * (u ^ 2 * h ^ 2 / 2) := by
  have hs : ∑ j ∈ Finset.range m, cellMass (e j) (e (j + 1)) u = amplitudeMass (e m) u := by
    simpa [hstart, amplitudeMass, hb] using sum_cellMass e he m u
  constructor
  · rw [meshVariation, ← hs]
    apply Finset.sum_le_sum
    intro j _
    simp only [markedPrimePrefix_eq_landauSum hA hb]
    exact norm_increment_le_cellMass (he (Nat.le_succ _)) u
  · rw [← hs, meshProjection, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    simp only [markedPrimePrefix_eq_landauSum hA hb]
    exact increment_midpoint_defect_le (he (Nat.le_succ _)) (hw j (Finset.mem_range.mp hj)) u

/-- A correction computable from the zero-frequency prime prefix. -/
def meshRadius (A T u h : ℝ) : ℝ :=
  Real.cosh (|u| / 2) * primePrefix A T * (u ^ 2 * h ^ 2 / 2)

/-- The norm excess brackets the actual horizontal charge, with an explicit radius. -/
theorem variation_encloses_mass {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (e : ℕ → ℝ) (he : Monotone e) (hstart : e 0 = A) (m : ℕ) {h : ℝ}
    (hw : ∀ j < m, e (j + 1) - e j ≤ 2 * h) (u : ℝ) :
    meshVariation A e m u - primePrefix A (e m) ≤ coshMass (e m) u ∧
      coshMass (e m) u ≤ meshVariation A e m u - primePrefix A (e m) +
        meshRadius A (e m) u h := by
  obtain ⟨hu, hl⟩ := mesh_bounds hA hb e he hstart m hw u
  have hp := projection_le_variation A e m u
  have he' := mul_le_mul_of_nonneg_right (amplitudeMass_le_count (e m) u)
    (by positivity : 0 ≤ u ^ 2 * h ^ 2 / 2)
  rw [amplitudeMass_eq] at hu hl he'
  rw [meshRadius, primePrefix_eq_count hA hb]
  constructor <;> linarith

/-- Equally spaced height samples anchored at A. -/
def grid (A T : ℝ) (m j : ℕ) : ℝ := A + (T - A) * j / m

theorem grid_zero (A T : ℝ) (m : ℕ) : grid A T m 0 = A := by simp [grid]

theorem grid_end (A T : ℝ) {m : ℕ} (hm : 0 < m) : grid A T m m = T := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold grid
  rw [mul_div_cancel_right₀ _ hm']
  ring

theorem grid_monotone {A T : ℝ} (hAT : A ≤ T) (m : ℕ) : Monotone (grid A T m) := by
  intro i j hij
  unfold grid
  refine add_le_add le_rfl ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hij) (sub_nonneg.mpr hAT)) (Nat.cast_nonneg m)

theorem grid_step (A T : ℝ) (m j : ℕ) :
    grid A T m (j + 1) - grid A T m j = (T - A) / m := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

theorem grid_encloses_mass {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hAT : A ≤ T) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    meshVariation A (grid A T m) m u - primePrefix A T ≤ coshMass T u ∧
      coshMass T u ≤ meshVariation A (grid A T m) m u - primePrefix A T +
        meshRadius A T u ((T - A) / m / 2) := by
  have hw : ∀ j < m, grid A T m (j + 1) - grid A T m j ≤ 2 * ((T - A) / m / 2) := by
    intro j _
    rw [grid_step]
    linarith
  simpa only [grid_end A T hm] using variation_encloses_mass hA hb (grid A T m)
    (grid_monotone hAT m) (grid_zero A T m) m hw u

/--
info: 'RiemannResearch.Analysis.PrimeContourVariation.grid_encloses_mass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grid_encloses_mass

end RiemannResearch.Analysis.PrimeContourVariation
