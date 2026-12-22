/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact finite coupling of two marked Gibbs fields

This file isolates the finite identity that must precede any Brownian, SHE,
last-passage, or Airy limit involving two prime families.  The same finite
state carries the base energy and both marks.  Thus no independence of the
two marks is inserted by changing probability spaces.

The Gibbs covariance pair identity is a deterministic polarization identity.
After exponentiating the two marks, it expresses their mixed partition
numerator as a signed pair sum.  Consequently nonnegativity requires an
explicit co-monotonicity input.  Without such an input the mixed numerator
has no fixed sign; this is the finite obstruction that a joint invariance
principle must retain.
-/

noncomputable section

open scoped BigOperators

namespace RiemannResearch.Analysis.TwoMarkGibbsCoupling

variable {ι : Type*} [Fintype ι]

/-- A finite positive-temperature partition function. -/
def partition (β : ℝ) (E : ι → ℝ) : ℝ :=
  ∑ i, Real.exp (β * E i)

/-- The signed mixed numerator for two marks on the same finite ensemble. -/
def mixedNumerator (β : ℝ) (A P Q : ι → ℝ) : ℝ :=
  partition β (fun i => A i + P i + Q i) * partition β A -
    partition β (fun i => A i + P i) * partition β (fun i => A i + Q i)

/-- Algebraic covariance polarization, before specializing to Gibbs weights. -/
theorem covariance_pair_identity (w p q : ι → ℝ) :
    2 * ((∑ i, w i * p i * q i) * (∑ i, w i) -
      (∑ i, w i * p i) * (∑ i, w i * q i)) =
      ∑ i, ∑ j, w i * w j * (p i - p j) * (q i - q j) := by
  have hcross :
      (∑ i, ∑ j, w i * w j * p j * q i) =
        ∑ i, ∑ j, w i * w j * p i * q j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiag :
      (∑ i, ∑ j, w i * w j * p j * q j) =
        ∑ i, ∑ j, w i * w j * p i * q i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hleftDiag :
      (∑ i, ∑ j, w i * p i * q i * w j) =
        ∑ i, ∑ j, w i * w j * p i * q i := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hleftCross :
      (∑ i, ∑ j, w i * p i * w j * q j) =
        ∑ i, ∑ j, w i * w j * p i * q j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  ring_nf
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcross, hdiag, hleftDiag, hleftCross]
  ring

/-- Exact signed pair expansion of the mixed two-mark partition numerator. -/
theorem gibbs_covariance_pair_identity (β : ℝ) (A P Q : ι → ℝ) :
    2 * mixedNumerator β A P Q =
      ∑ i, ∑ j,
        (Real.exp (β * A i) * Real.exp (β * A j)) *
          (Real.exp (β * P i) - Real.exp (β * P j)) *
          (Real.exp (β * Q i) - Real.exp (β * Q j)) := by
  have hAPQ :
      partition β (fun i => A i + P i + Q i) =
        ∑ i, Real.exp (β * A i) * Real.exp (β * P i) * Real.exp (β * Q i) := by
    unfold partition
    apply Finset.sum_congr rfl
    intro i _
    rw [show β * (A i + P i + Q i) =
      β * A i + β * P i + β * Q i by ring, Real.exp_add, Real.exp_add]
  have hAP :
      partition β (fun i => A i + P i) =
        ∑ i, Real.exp (β * A i) * Real.exp (β * P i) := by
    unfold partition
    apply Finset.sum_congr rfl
    intro i _
    rw [show β * (A i + P i) = β * A i + β * P i by ring, Real.exp_add]
  have hAQ :
      partition β (fun i => A i + Q i) =
        ∑ i, Real.exp (β * A i) * Real.exp (β * Q i) := by
    unfold partition
    apply Finset.sum_congr rfl
    intro i _
    rw [show β * (A i + Q i) = β * A i + β * Q i by ring, Real.exp_add]
  rw [mixedNumerator, hAPQ, hAP, hAQ]
  exact covariance_pair_identity
    (fun i => Real.exp (β * A i))
    (fun i => Real.exp (β * P i))
    (fun i => Real.exp (β * Q i))

/-- Pair energy of one exponentiated mark under the common Gibbs base weight. -/
def markEnergy (β : ℝ) (A P : ι → ℝ) : ℝ :=
  ∑ i, ∑ j,
    (Real.exp (β * A i) * Real.exp (β * A j)) *
      (Real.exp (β * P i) - Real.exp (β * P j)) ^ 2

/-- Exact scaled-square identity for the two marked fields.
It retains the complete nonnegative remainder before any stochastic limit. -/
theorem gibbs_scaled_square_identity (β t : ℝ) (A P Q : ι → ℝ) :
    t ^ 2 * markEnergy β A P + markEnergy β A Q -
        4 * t * mixedNumerator β A P Q =
      ∑ i, ∑ j,
        (Real.exp (β * A i) * Real.exp (β * A j)) *
          (t * (Real.exp (β * P i) - Real.exp (β * P j)) -
            (Real.exp (β * Q i) - Real.exp (β * Q j))) ^ 2 := by
  calc
    t ^ 2 * markEnergy β A P + markEnergy β A Q -
          4 * t * mixedNumerator β A P Q =
        t ^ 2 * markEnergy β A P + markEnergy β A Q -
          2 * t * (2 * mixedNumerator β A P Q) := by ring
    _ = t ^ 2 * markEnergy β A P + markEnergy β A Q -
          2 * t * (∑ i, ∑ j,
            (Real.exp (β * A i) * Real.exp (β * A j)) *
              (Real.exp (β * P i) - Real.exp (β * P j)) *
              (Real.exp (β * Q i) - Real.exp (β * Q j))) := by
        rw [gibbs_covariance_pair_identity]
    _ = ∑ i, ∑ j,
          (Real.exp (β * A i) * Real.exp (β * A j)) *
            (t * (Real.exp (β * P i) - Real.exp (β * P j)) -
              (Real.exp (β * Q i) - Real.exp (β * Q j))) ^ 2 := by
        unfold markEnergy
        simp only [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- Every single-mark pair energy is nonnegative. -/
theorem markEnergy_nonneg (β : ℝ) (A P : ι → ℝ) :
    0 ≤ markEnergy β A P := by
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (sq_nonneg _)

/-- One-sided scaled control of the mixed numerator by the two pair energies. -/
theorem gibbs_scaled_upper (β t : ℝ) (A P Q : ι → ℝ) :
    4 * t * mixedNumerator β A P Q ≤
      t ^ 2 * markEnergy β A P + markEnergy β A Q := by
  have hs : 0 ≤ ∑ i, ∑ j,
      (Real.exp (β * A i) * Real.exp (β * A j)) *
        (t * (Real.exp (β * P i) - Real.exp (β * P j)) -
          (Real.exp (β * Q i) - Real.exp (β * Q j))) ^ 2 := by
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (sq_nonneg _)
  rw [← gibbs_scaled_square_identity β t A P Q] at hs
  linarith

/-- Two-sided stability: no mixed interaction can exceed the scaled marginal energies. -/
theorem gibbs_scaled_abs_bound (β t : ℝ) (A P Q : ι → ℝ) :
    |4 * t * mixedNumerator β A P Q| ≤
      t ^ 2 * markEnergy β A P + markEnergy β A Q := by
  rw [abs_le]
  constructor
  · have h := gibbs_scaled_upper β (-t) A P Q
    nlinarith
  · exact gibbs_scaled_upper β t A P Q

/-- Co-monotone exponentiated marks have a nonnegative mixed numerator.
The hypothesis is separate from RH, GRH, GUE, simplicity, and
Hardy--Littlewood. -/
theorem mixedNumerator_nonneg (β : ℝ) (A P Q : ι → ℝ)
    (hmono : ∀ i j,
      0 ≤ (Real.exp (β * P i) - Real.exp (β * P j)) *
        (Real.exp (β * Q i) - Real.exp (β * Q j))) :
    0 ≤ mixedNumerator β A P Q := by
  have hs : 0 ≤ ∑ i, ∑ j,
      (Real.exp (β * A i) * Real.exp (β * A j)) *
        (Real.exp (β * P i) - Real.exp (β * P j)) *
        (Real.exp (β * Q i) - Real.exp (β * Q j)) := by
    exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => by
        simpa only [mul_assoc] using
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hmono i j)
  rw [← gibbs_covariance_pair_identity β A P Q] at hs
  linarith

/-- A constant second mark has exactly zero mixed interaction. -/
theorem mixedNumerator_const_right (β c : ℝ) (A P : ι → ℝ) :
    mixedNumerator β A P (fun _ => c) = 0 := by
  have h := gibbs_covariance_pair_identity β A P (fun _ => c)
  simp at h
  linarith

/-- The same vanishing statement with the two marks interchanged. -/
theorem mixedNumerator_const_left (β c : ℝ) (A Q : ι → ℝ) :
    mixedNumerator β A (fun _ => c) Q = 0 := by
  have h := gibbs_covariance_pair_identity β A (fun _ => c) Q
  simp at h
  linarith

#print axioms covariance_pair_identity
#print axioms gibbs_covariance_pair_identity
#print axioms mixedNumerator_nonneg
#print axioms markEnergy_nonneg
#print axioms gibbs_scaled_square_identity
#print axioms gibbs_scaled_upper
#print axioms gibbs_scaled_abs_bound

end RiemannResearch.Analysis.TwoMarkGibbsCoupling
