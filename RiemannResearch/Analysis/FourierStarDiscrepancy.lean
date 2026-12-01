/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SortedPhaseMatching
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Optimizing the Erdős–Turán sum for quadratic harmonic errors

The classical Erdős–Turán inequality is an explicit input in its
one-dimensional star-discrepancy form (Kuipers and Niederreiter, *Uniform
Distribution of Sequences*, Chapter 2, Theorem 2.5). All sums, the floor
in the cutoff, and the resulting error bound are evaluated below.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.SortedPhaseMatching

def fourierCoeff {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℂ :=
  (∑ j, (turnPhase (x j)) ^ k) / n

/-- A single universal constant, independent of the tuple and of the cutoff. -/
def ErdosTuranStar (E : ℝ) : Prop :=
  ∀ {n : ℕ} (x : Fin n → ℝ), 0 < n → (∀ j, x j ∈ Set.Ico (0 : ℝ) 1) →
    ∀ H : ℕ, 0 < H → StarBound x (E *
      (1 / (H : ℝ) + ∑ k ∈ Finset.Icc 1 H, ‖fourierCoeff x k‖ / k))

/-- If the kth coefficient costs at most F + G k², summing with weight 1/k
costs at most F (1 + log H) + G H². -/
theorem fourier_star_le {n H : ℕ} {x : Fin n → ℝ} (hn : 0 < n)
    (hx : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) {E F G : ℝ}
    (hE : 0 ≤ E) (hET : ErdosTuranStar E) (hF : 0 ≤ F) (hG : 0 ≤ G) (hH : 0 < H)
    (hm : ∀ k ∈ Finset.Icc 1 H, ‖fourierCoeff x k‖ ≤ F + G * (k : ℝ) ^ 2) :
    StarBound x (E * (1 / (H : ℝ) + F * (1 + Real.log H) + G * (H : ℝ) ^ 2)) := by
  have hsum : (∑ k ∈ Finset.Icc 1 H, ‖fourierCoeff x k‖ / k) ≤
      F * (1 + Real.log H) + G * (H : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 H, (F * (k : ℝ)⁻¹ + G * H) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 0 < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hkH : (k : ℝ) ≤ H := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        calc
          _ ≤ (F + G * (k : ℝ) ^ 2) / k := div_le_div_of_nonneg_right (hm k hk) hk1.le
          _ = F * (k : ℝ)⁻¹ + G * k := by field_simp [hk1.ne'] <;> ring
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hkH hG)
      _ = F * (harmonic H : ℝ) + G * (H : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, harmonic_eq_sum_Icc]
        simp [Rat.cast_sum, Nat.card_Icc, nsmul_eq_mul] <;> ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log H) hF) le_rfl
  intro t ht
  exact (hET x hn hx H hH t ht).trans (mul_le_mul_of_nonneg_left (by linarith) hE)

/-- Choose H = ⌊R⌋ for R = L^(1/3). The constant is uniform in the sample
size and the floor costs at most a factor of two in the reciprocal term. -/
theorem cubeRoot_fourier_star_le {n : ℕ} {x : Fin n → ℝ} (hn : 0 < n)
    (hx : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1) {E A B R : ℝ} (hE : 0 ≤ E)
    (hET : ErdosTuranStar E) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 2 ≤ R)
    (hm : ∀ k ∈ Finset.Icc 1 ⌊R⌋₊,
      ‖fourierCoeff x k‖ ≤ A / R ^ 3 + (B / R ^ 3) * (k : ℝ) ^ 2) :
    StarBound x (E * (2 + A + B) / R) := by
  let H := ⌊R⌋₊
  have hR0 : 0 < R := by linarith
  have hHR : (H : ℝ) ≤ R := Nat.floor_le hR0.le
  have hH2 : R ≤ 2 * (H : ℝ) := by
    have h := Nat.lt_floor_add_one R
    change R < (H : ℝ) + 1 at h
    linarith
  have hH0 : 0 < (H : ℝ) := by linarith
  have hH : 0 < H := by exact_mod_cast hH0
  have h1 : 1 / (H : ℝ) ≤ 2 / R := (div_le_div_iff₀ hH0 hR0).mpr (by linarith)
  have hlog : 1 + Real.log H ≤ R ^ 2 := by
    nlinarith [Real.log_le_sub_one_of_pos hH0, sq_nonneg (R - 1)]
  have hsq : (H : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hH0.le hHR _
  have h2 : (A / R ^ 3) * (1 + Real.log H) ≤ A / R := by
    calc
      _ ≤ (A / R ^ 3) * R ^ 2 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by field_simp [hR0.ne']
  have h3 : (B / R ^ 3) * (H : ℝ) ^ 2 ≤ B / R := by
    calc
      _ ≤ (B / R ^ 3) * R ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by field_simp [hR0.ne']
  intro t ht
  apply (fourier_star_le hn hx hE hET (div_nonneg hA (by positivity))
    (div_nonneg hB (by positivity)) hH hm t ht).trans
  calc
    _ ≤ E * (2 / R + A / R + B / R) := mul_le_mul_of_nonneg_left (by linarith only [h1,h2,h3]) hE
    _ = _ := by ring

end RiemannResearch.Analysis.SortedPhaseMatching
