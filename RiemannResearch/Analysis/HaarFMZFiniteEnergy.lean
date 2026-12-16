/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positive Haar–FMZ energy and the full signed error

Source: user-provided Haar–FMZ prime energy note, page 2, (1)–(2).
Ford, Meng and Zaharescu, arXiv:1511.06814, motivate the mode normalization.
No tensor comparison is used. The actual coefficient estimate is proved in
HaarFMZActualEnergy from the project's unconditional rational ordinate bound.
-/

noncomputable section
namespace RiemannResearch.Analysis.HaarFMZEnergy

open Real

/-- Retain the signed linear defect and its nonnegative quadratic correction. -/
theorem energy_split {ι : Type*} (S : Finset ι) (w b : ι → ℝ) (z : ι → ℂ) :
    (∑ i ∈ S, w i * ‖z i‖ ^ 2) - ∑ i ∈ S, w i * b i ^ 2 =
      (∑ i ∈ S, w i * ‖z i + (b i : ℂ)‖ ^ 2) -
      2 * ∑ i ∈ S, w i * b i * (z i + (b i : ℂ)).re := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.ofReal_re, Complex.add_im, Complex.ofReal_im]
  ring

/-- A uniform error in complex coefficients gives a weighted energy estimate. -/
theorem weighted_energy_transfer {ι : Type*} (S : Finset ι)
    (w b : ι → ℝ) (z : ι → ℂ) (E : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (herr : ∀ i ∈ S, ‖z i + (b i : ℂ)‖ ≤ E) :
    |(∑ i ∈ S, w i * ‖z i‖ ^ 2) - ∑ i ∈ S, w i * b i ^ 2| ≤
      2 * E * (∑ i ∈ S, w i * b i) + E ^ 2 * ∑ i ∈ S, w i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have wb := hw i hi
  have bb := hb i hi
  have h : |‖z i‖ - b i| ≤ E := by
    have h₀ := (abs_norm_sub_norm_le (z i) (-(b i : ℂ)))
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg bb,
      sub_neg_eq_add] at h₀
    exact h₀.trans (herr i hi)
  have ep := (abs_nonneg _).trans h
  have hs : ‖z i‖ + b i ≤ 2 * b i + E := by linarith [(abs_le.mp h).2]
  have hn : 0 ≤ ‖z i‖ + b i := add_nonneg (norm_nonneg _) bb
  have hid : ‖z i‖ ^ 2 - b i ^ 2 = (‖z i‖ - b i) * (‖z i‖ + b i) := by ring
  rw [← mul_sub, hid, abs_mul, abs_of_nonneg wb, abs_mul, abs_of_nonneg hn]
  calc
    _ ≤ w i * (E * (2 * b i + E)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h hs hn ep) wb
    _ = _ := by ring

/-- Squaring the leading Fourier mode with this weight gives exactly the
prime weight of the finite comparison. -/
theorem prime_energy_identity (p W : ℝ) (hp : 1 < p) :
    (4 * π ^ 2 * W * (1 - 1 / p) / log p) *
      (log p / (2 * π * √p)) ^ 2 = W * ((p - 1) / p ^ 2 * log p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hl : log p ≠ 0 := (Real.log_pos hp).ne'
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  rw [div_pow, mul_pow, Real.sq_sqrt hp₀.le]
  field_simp
  ring


/-- Weight for reading a general log-prime sum from the squared mode. -/
def energyWeight (p A : ℝ) := 4 * π ^ 2 * A * p / log p

theorem log_energy_identity (p A : ℝ) (hp : 1 < p) :
    energyWeight p A * (log p / (2 * π * √p)) ^ 2 = A * log p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hl := (Real.log_pos hp).ne'
  have hπ := Real.pi_pos.ne'
  rw [energyWeight, div_pow, mul_pow, Real.sq_sqrt hp₀.le]
  field_simp
  ring

/-- A uniform loss for any positive weighting, even when chosen after observing z. -/
theorem uniform_sum_bound {ι : Type*} (S : Finset ι) (w b : ι → ℝ) (z : ι → ℂ)
    {Y C : ℝ} (hY : 1 ≤ Y) (hC : 0 < C) (hcard : (S.card : ℝ) ≤ Y)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ C * Y)
    (hb : ∀ i ∈ S, 0 ≤ b i ∧ b i ≤ Y)
    (herr : ∀ i ∈ S, ‖z i + (b i : ℂ)‖ ≤ 1 / Y ^ 5) :
    |(∑ i ∈ S, w i * ‖z i‖ ^ 2) - ∑ i ∈ S, w i * b i ^ 2| ≤ 3*C/Y^2 := by
  have hy := zero_lt_one.trans_le hY
  have he : 1 / Y^5 ≤ Y := (div_le_one_of_le₀ (one_le_pow₀ hY) (by positivity)).trans hY
  have sw : ∑ i ∈ S, w i ≤ Y * (C*Y) := by
    refine (Finset.sum_le_sum (s := S) (fun i hi => (hw i hi).2)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
  have sb : ∑ i ∈ S, w i * b i ≤ Y * (C*Y*Y) := by
    refine (Finset.sum_le_sum (s := S) (fun i hi =>
      mul_le_mul (hw i hi).2 (hb i hi).2 (hb i hi).1 (by positivity))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
  refine (weighted_energy_transfer S w b z _ (fun i hi => (hw i hi).1)
    (fun i hi => (hb i hi).1) herr).trans ?_
  calc
    _ ≤ 2*(1/Y^5)*(Y*(C*Y*Y)) + (1/Y^5)*(1/Y^5)*(Y*(C*Y)) := by
      rw [sq (1/Y^5)]
      gcongr
    _ ≤ 2*(1/Y^5)*(Y*(C*Y*Y)) + Y*(1/Y^5)*(Y*(C*Y)) := by gcongr
    _ = _ := by field_simp; ring

end RiemannResearch.Analysis.HaarFMZEnergy
