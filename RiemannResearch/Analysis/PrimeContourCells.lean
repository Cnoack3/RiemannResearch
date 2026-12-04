/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualRationalLandauRightLine
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Demodulating a signed prime rectangle on a height interval

The signed residue formula and functional-equation reflection in the imported
actual-zero modules identify the rectangle with a sum of phases having positive
cosh weights. Rotating by the phase at the midpoint produces an exact
nonnegative trigonometric remainder. An interval may contain repeated zeros
or distinct zeros sharing an ordinate. The frequency is arbitrary and fixed.
-/

noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeContourCells

open ActualZeroOrdinate ActualZeroCoshMass ZeroOrdinate

/-- The reflected amplitude with its full analytic multiplicity. -/
def markWeight (u : ℝ) (ρ : ℂ) : ℝ :=
  (zeroMult ρ : ℝ) * Real.cosh (u * (ρ.re - 1 / 2))

theorem markWeight_nonneg (u : ℝ) (ρ : ℂ) : 0 ≤ markWeight u ρ :=
  mul_nonneg (Nat.cast_nonneg _) (Real.cosh_pos _).le

/-- Total componentwise amplitude of the zeros in (a,b]. -/
def cellMass (a b u : ℝ) : ℝ :=
  ∑ ρ ∈ cutoff b \ cutoff a, markWeight u ρ

/-- The real part of the complete signed rectangle after removing the phase at c. -/
def centeredCell (a b c u : ℝ) : ℝ :=
  (phase u (-c) * primeRectangleAmplitude a b u).re

private theorem centered_phase (u c t : ℝ) :
    phase u (-c) * phase u t = phase u (t - c) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Rotation reads the cosine phase of each real weighted atom. -/
theorem project_weighted_sum (s : Finset ℂ) (w : ℂ → ℝ) (c u : ℝ) :
    (phase u (-c) * ∑ ρ ∈ s, (w ρ : ℂ) * phase u ρ.im).re =
      ∑ ρ ∈ s, w ρ * Real.cos (u * (ρ.im - c)) := by
  classical
  rw [Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [show phase u (-c) * ((w ρ : ℂ) * phase u ρ.im) =
      (w ρ : ℂ) * (phase u (-c) * phase u ρ.im) by ring, centered_phase]
  simp [phase, Complex.mul_re, Complex.exp_re]

/-- The four signed sides recover the increment, for arbitrary regular endpoints. -/
theorem rectangle_eq_increment {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hga : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ a)
    (hgb : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ b) (u : ℝ) :
    primeRectangleAmplitude a b u = landauSum b u - landauSum a u := by
  have h := landauSum_sub_eq_four_sides a b u ha hab hga hgb
  rw [rightLandauLine_eq_kernel_tsum] at h
  exact h.symm

/-- Reflection on both inclusive cutoffs preserves ties and every analytic order. -/
theorem increment_eq_cell_sum {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    landauSum b u - landauSum a u =
      ∑ ρ ∈ cutoff b \ cutoff a, (markWeight u ρ : ℂ) * phase u ρ.im := by
  classical
  rw [landauSum_eq_cosh, landauSum_eq_cosh]
  simp only [sum]
  have hterm (ρ : ℂ) : (zeroMult ρ : ℂ) *
      (phase u ρ.im * (Real.cosh (u * (ρ.re - 1 / 2)) : ℂ)) =
        (markWeight u ρ : ℂ) * phase u ρ.im := by
    unfold markWeight
    push_cast
    ring
  simp_rw [hterm]
  exact (eq_sub_of_add_eq (Finset.sum_sdiff (f := fun ρ =>
    (markWeight u ρ : ℂ) * phase u ρ.im) (cutoff_subset_of_le hab))).symm

/-- Reflection on the two cumulative cutoffs preserves ties and every order. -/
theorem rectangle_eq_cell_sum {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hga : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ a)
    (hgb : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ b) (u : ℝ) :
    primeRectangleAmplitude a b u =
      ∑ ρ ∈ cutoff b \ cutoff a, (markWeight u ρ : ℂ) * phase u ρ.im := by
  rw [rectangle_eq_increment ha hab hga hgb, increment_eq_cell_sum hab]

/-- Exact error of a real centered observation. All summands are nonnegative. -/
theorem cellMass_sub_increment_projection {a b : ℝ} (hab : a ≤ b) (c u : ℝ) :
    cellMass a b u - (phase u (-c) * (landauSum b u - landauSum a u)).re =
      ∑ ρ ∈ cutoff b \ cutoff a, markWeight u ρ * (1 - Real.cos (u * (ρ.im - c))) := by
  classical
  rw [increment_eq_cell_sum hab, project_weighted_sum, cellMass, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  ring

/-- Exact error of a real centered observation. All summands are nonnegative. -/
theorem cellMass_sub_centered_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hga : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ a)
    (hgb : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ b) (c u : ℝ) :
    cellMass a b u - centeredCell a b c u =
      ∑ ρ ∈ cutoff b \ cutoff a, markWeight u ρ * (1 - Real.cos (u * (ρ.im - c))) := by
  rw [centeredCell, rectangle_eq_increment ha hab hga hgb, cellMass_sub_increment_projection hab]

theorem cellMass_sub_centered_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hga : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ a)
    (hgb : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ b) (c u : ℝ) :
    0 ≤ cellMass a b u - centeredCell a b c u := by
  rw [cellMass_sub_centered_eq ha hab hga hgb]
  exact Finset.sum_nonneg fun ρ _ =>
    mul_nonneg (markWeight_nonneg _ _) (sub_nonneg.mpr (Real.cos_le_one _))

/-- A height interval of width at most 2h loses at most u²h²/2 of its mass. -/
theorem increment_midpoint_defect_le {a b h : ℝ} (hab : a ≤ b) (hw : b - a ≤ 2 * h)
    (u : ℝ) :
    cellMass a b u - (phase u (-((a + b) / 2)) * (landauSum b u - landauSum a u)).re ≤
      cellMass a b u * (u ^ 2 * h ^ 2 / 2) := by
  classical
  rw [cellMass_sub_increment_projection hab, cellMass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ρ hρ
  obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hρ
  obtain ⟨hz, hp, ht⟩ := mem_cutoff.mp hb
  have hlo : a < ρ.im := lt_of_not_ge fun hs => hn (mem_cutoff.mpr ⟨hz, hp, hs⟩)
  have hhalf : |ρ.im - (a + b) / 2| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hhalf 2
  rw [sq_abs] at hs
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg u)
  have hc : 1 - (u * (ρ.im - (a + b) / 2)) ^ 2 / 2 ≤
      Real.cos (u * (ρ.im - (a + b) / 2)) := Real.one_sub_sq_div_two_le_cos
  apply mul_le_mul_of_nonneg_left _ (markWeight_nonneg _ _)
  nlinarith only [hc, hm]

/-- A height interval of width at most 2h loses at most u²h²/2 of its mass. -/
theorem midpoint_defect_le {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hw : b - a ≤ 2 * h)
    (hga : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ a)
    (hgb : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ b) (u : ℝ) :
    cellMass a b u - centeredCell a b ((a + b) / 2) u ≤
      cellMass a b u * (u ^ 2 * h ^ 2 / 2) := by
  rw [centeredCell, rectangle_eq_increment ha hab hga hgb]
  exact increment_midpoint_defect_le hab hw u

/-- Triangle bound on the complete increment, also at zero ordinates. -/
theorem norm_increment_le_cellMass {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ‖landauSum b u - landauSum a u‖ ≤ cellMass a b u := by
  classical
  rw [increment_eq_cell_sum hab]
  calc
    _ ≤ ∑ ρ ∈ cutoff b \ cutoff a, ‖(markWeight u ρ : ℂ) * phase u ρ.im‖ :=
      norm_sum_le _ _
    _ = _ := by simp [cellMass, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (markWeight_nonneg _ _)]

/-- Taking the complex norm recovers at least as much mass as projecting
onto any chosen phase, and never exceeds the total reflected amplitude. -/
theorem cell_norm_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hga : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ a)
    (hgb : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ b) (c u : ℝ) :
    centeredCell a b c u ≤ ‖primeRectangleAmplitude a b u‖ ∧
      ‖primeRectangleAmplitude a b u‖ ≤ cellMass a b u := by
  classical
  constructor
  · simpa [centeredCell, norm_mul] using
      Complex.re_le_norm (phase u (-c) * primeRectangleAmplitude a b u)
  · rw [rectangle_eq_increment ha hab hga hgb]
    exact norm_increment_le_cellMass hab u

/--
info: 'RiemannResearch.Analysis.PrimeContourCells.cellMass_sub_centered_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cellMass_sub_centered_eq

/--
info: 'RiemannResearch.Analysis.PrimeContourCells.midpoint_defect_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_defect_le

end RiemannResearch.Analysis.PrimeContourCells
