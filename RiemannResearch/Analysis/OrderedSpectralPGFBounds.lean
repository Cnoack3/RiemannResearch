/-
Copyright (c) 2026 Christian Noack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Noack
-/
import RiemannResearch.Analysis.OrderedSpectralHoleBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

/-!
# Sharp PGF bounds for ordered spectra on the closed unit disk

The functions in this file are explicit scalar products. Identifying them with
count generating functions or Fredholm determinants is a separate provider.
For ordered spectra in `[0,1]`, the factors have norm at most one when the
complex argument lies in the closed unit disk. Exact insertion telescoping
then removes the exponential amplification from a general perturbation bound.

The count-law interpretation is Theorem 7 of Hough--Krishnapur--Peres--Virag,
*Determinantal Processes and Independence*, Probability Surveys 3 (2006),
206--229, https://doi.org/10.1214/154957806000000078.

RH/DPP consumer: finite-mode truncations of the sparse Mellin window
compression, with the mass increment identified separately with omitted
local mass. These scalar bounds do not assume a zeta point-process identity.
-/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.OrderedSpectralPGFBounds

open OrderedSpectralHoleBounds

variable {ι : Type*}

def realPGF (s : Finset ι) (a : ι → ℝ) (z : ℝ) : ℝ :=
  ∏ i ∈ s, (1 + (z - 1) * a i)

def complexPGF (s : Finset ι) (a : ι → ℝ) (z : ℂ) : ℂ :=
  ∏ i ∈ s, (1 + (z - 1) * (a i : ℂ))

/-- Exact reduction to a hole product after thinning the spectral parameters. -/
theorem realPGF_eq_scaled_holeProduct (s : Finset ι) (a : ι → ℝ) (z : ℝ) :
    realPGF s a z = holeProduct s (fun i => (1 - z) * a i) := by
  unfold realPGF holeProduct
  apply Finset.prod_congr rfl
  intro i hi
  ring

theorem massIncrement_scaled (s : Finset ι) (a b : ι → ℝ) (c : ℝ) :
    massIncrement s (fun i => c * a i) (fun i => c * b i) =
      c * massIncrement s a b := by
  unfold massIncrement
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- On the real unit interval the PGF error has its sign and sharp constant. -/
theorem realPGF_difference_bounds (s : Finset ι) (a b : ι → ℝ) (z : ℝ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ realPGF s a z - realPGF s b z ∧
      realPGF s a z - realPGF s b z ≤ (1 - z) * massIncrement s a b := by
  have hc : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have hscaled : ∀ i ∈ s,
      0 ≤ (1 - z) * a i ∧ (1 - z) * a i ≤ (1 - z) * b i ∧
        (1 - z) * b i ≤ 1 := by
    intro i hi
    refine ⟨mul_nonneg hc (h i hi).1,
      mul_le_mul_of_nonneg_left (h i hi).2.1 hc, ?_⟩
    calc
      (1 - z) * b i ≤ (1 - z) * 1 :=
        mul_le_mul_of_nonneg_left (h i hi).2.2 hc
      _ ≤ 1 := by linarith [hz.1]
  have hb := holeProduct_difference_bounds s
    (fun i => (1 - z) * a i) (fun i => (1 - z) * b i) hscaled
  rw [← realPGF_eq_scaled_holeProduct s a z,
    ← realPGF_eq_scaled_holeProduct s b z, massIncrement_scaled] at hb
  exact hb

/-- The complex factor is a convex combination of one and the PGF argument. -/
theorem complex_factor_eq_convexCombination (t : ℝ) (z : ℂ) :
    1 + (z - 1) * (t : ℂ) = ((1 - t : ℝ) : ℂ) + z * (t : ℂ) := by
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem complex_factor_norm_le_one (t : ℝ) (z : ℂ)
    (ht : 0 ≤ t ∧ t ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖1 + (z - 1) * (t : ℂ)‖ ≤ 1 := by
  rw [complex_factor_eq_convexCombination]
  calc
    ‖((1 - t : ℝ) : ℂ) + z * (t : ℂ)‖ ≤
        ‖((1 - t : ℝ) : ℂ)‖ + ‖z * (t : ℂ)‖ := norm_add_le _ _
    _ = (1 - t) + ‖z‖ * t := by
      rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Complex.norm_of_nonneg ht.1]
    _ ≤ (1 - t) + 1 * t :=
      by linarith only [mul_le_mul_of_nonneg_right hz ht.1]
    _ = 1 := by ring

theorem complexPGF_insert [DecidableEq ι]
    (i : ι) (s : Finset ι) (hi : i ∉ s) (a : ι → ℝ) (z : ℂ) :
    complexPGF (insert i s) a z =
      (1 + (z - 1) * (a i : ℂ)) * complexPGF s a z := by
  simp only [complexPGF, Finset.prod_insert hi]

/-- Exact insertion identity, before estimating either term. -/
theorem complexPGF_insert_difference [DecidableEq ι]
    (i : ι) (s : Finset ι) (hi : i ∉ s) (a b : ι → ℝ) (z : ℂ) :
    complexPGF (insert i s) a z - complexPGF (insert i s) b z =
      (1 + (z - 1) * (b i : ℂ)) * (complexPGF s a z - complexPGF s b z) +
        (1 - z) * ((b i - a i : ℝ) : ℂ) * complexPGF s a z := by
  rw [complexPGF_insert i s hi a z, complexPGF_insert i s hi b z]
  simp only [Complex.ofReal_sub]
  ring

theorem complexPGF_norm_le_one (s : Finset ι) (a : ι → ℝ) (z : ℂ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖complexPGF s a z‖ ≤ 1 := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp [complexPGF]
  | @insert i s hi ih =>
      intro h
      have hi' := h i (Finset.mem_insert_self i s)
      have hs : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 :=
        fun j hj => h j (Finset.mem_insert_of_mem hj)
      have htail := ih hs
      rw [complexPGF_insert i s hi a z, norm_mul]
      calc
        ‖1 + (z - 1) * (a i : ℂ)‖ * ‖complexPGF s a z‖ ≤
            1 * ‖complexPGF s a z‖ :=
          mul_le_mul_of_nonneg_right (complex_factor_norm_le_one (a i) z hi' hz)
            (norm_nonneg _)
        _ ≤ 1 := by simpa only [one_mul] using htail

/-- Sharp unit-disk estimate. No exponential amplification occurs because
every factor is a convex combination of `1` and `z`. -/
theorem complexPGF_difference_norm_le_one_sub (s : Finset ι) (a b : ι → ℝ) (z : ℂ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖complexPGF s a z - complexPGF s b z‖ ≤ ‖1 - z‖ * massIncrement s a b := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp [complexPGF, massIncrement]
  | @insert i s hi ih =>
      intro h
      have hi' := h i (Finset.mem_insert_self i s)
      have hs : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ b j ∧ b j ≤ 1 :=
        fun j hj => h j (Finset.mem_insert_of_mem hj)
      have htail := ih hs
      have ha : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 :=
        fun j hj => ⟨(hs j hj).1, (hs j hj).2.1.trans (hs j hj).2.2⟩
      have hpa := complexPGF_norm_le_one s a z ha hz
      have hfactor := complex_factor_norm_le_one (b i) z
        ⟨hi'.1.trans hi'.2.1, hi'.2.2⟩ hz
      have hdelta : 0 ≤ b i - a i := sub_nonneg.mpr hi'.2.1
      rw [complexPGF_insert_difference i s hi a b z]
      calc
        ‖(1 + (z - 1) * (b i : ℂ)) * (complexPGF s a z - complexPGF s b z) +
            (1 - z) * ((b i - a i : ℝ) : ℂ) * complexPGF s a z‖ ≤
            ‖(1 + (z - 1) * (b i : ℂ)) * (complexPGF s a z - complexPGF s b z)‖ +
              ‖(1 - z) * ((b i - a i : ℝ) : ℂ) * complexPGF s a z‖ := norm_add_le _ _
        _ = ‖1 + (z - 1) * (b i : ℂ)‖ * ‖complexPGF s a z - complexPGF s b z‖ +
            (‖1 - z‖ * (b i - a i)) * ‖complexPGF s a z‖ := by
          simp only [norm_mul, Complex.norm_of_nonneg hdelta]
        _ ≤ 1 * ‖complexPGF s a z - complexPGF s b z‖ +
            (‖1 - z‖ * (b i - a i)) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hpa (mul_nonneg (norm_nonneg _) hdelta))
        _ ≤ ‖1 - z‖ * massIncrement s a b + ‖1 - z‖ * (b i - a i) := by
          simp only [one_mul, mul_one]
          linarith only [htail]
        _ = ‖1 - z‖ * massIncrement (insert i s) a b := by
          simp only [massIncrement, Finset.sum_insert hi]
          ring

/-- Conventional PGF notation for the unit-disk bound. -/
theorem complexPGF_difference_norm_le (s : Finset ι) (a b : ι → ℝ) (z : ℂ)
    (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖complexPGF s a z - complexPGF s b z‖ ≤ ‖z - 1‖ * massIncrement s a b := by
  simpa only [norm_sub_rev (1 : ℂ) z] using
    complexPGF_difference_norm_le_one_sub s a b z h hz

/-- Real limit transfer with the representations and mass limit explicit. -/
theorem realPGF_limit_difference_bounds (a b : ℕ → ℝ) (z A B delta : ℝ)
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (hA : Tendsto (fun n => realPGF (Finset.range n) a z) atTop (𝓝 A))
    (hB : Tendsto (fun n => realPGF (Finset.range n) b z) atTop (𝓝 B))
    (hdelta : Tendsto (fun n => massIncrement (Finset.range n) a b)
      atTop (𝓝 delta)) :
    0 ≤ A - B ∧ A - B ≤ (1 - z) * delta := by
  have hf (n : ℕ) := realPGF_difference_bounds (Finset.range n) a b z
    (fun i _ => h i) hz
  have hnonneg : -(A - B) ≤ 0 := by
    apply le_of_tendsto (hA.sub hB).neg
    exact Eventually.of_forall (fun n => by linarith [(hf n).1])
  have hupper : (A - B) - (1 - z) * delta ≤ 0 := by
    apply le_of_tendsto ((hA.sub hB).sub (hdelta.const_mul (1 - z)))
    exact Eventually.of_forall (fun n => by linarith [(hf n).2])
  constructor <;> linarith

/-- Complex unit-disk limit transfer, without an unstated probability-law or
Fredholm-determinant identification. -/
theorem complexPGF_limit_difference_norm_le (a b : ℕ → ℝ) (z A B : ℂ) (delta : ℝ)
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) (hz : ‖z‖ ≤ 1)
    (hA : Tendsto (fun n => complexPGF (Finset.range n) a z) atTop (𝓝 A))
    (hB : Tendsto (fun n => complexPGF (Finset.range n) b z) atTop (𝓝 B))
    (hdelta : Tendsto (fun n => massIncrement (Finset.range n) a b)
      atTop (𝓝 delta)) :
    ‖A - B‖ ≤ ‖z - 1‖ * delta := by
  have hf (n : ℕ) := complexPGF_difference_norm_le (Finset.range n) a b z
    (fun i _ => h i) hz
  have hupper : ‖A - B‖ - ‖z - 1‖ * delta ≤ 0 := by
    apply le_of_tendsto ((hA.sub hB).norm.sub (hdelta.const_mul ‖z - 1‖))
    exact Eventually.of_forall (fun n => by linarith [hf n])
  linarith

end RiemannResearch.Analysis.OrderedSpectralPGFBounds
