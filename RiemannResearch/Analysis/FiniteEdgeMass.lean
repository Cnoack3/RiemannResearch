/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.FiniteStrictTail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential weights of a finite counting function

The index type may label individual occurrences, even when their coordinates
coincide. Both endpoints are included in the counting function. The boundary
term in the exact finite layer cake is retained when estimating its integral.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace RiemannResearch.Analysis.FiniteEdgeMass

variable {ι : Type*}

/-- Number of labeled points at or below a threshold. -/
def count (s : Finset ι) (y : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, if y i ≤ t then (1 : ℝ) else 0

private theorem exp_linear_deriv (k t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (k*x)) (k * Real.exp (k*t)) t := by
  simpa only [Function.comp_def, id_eq, mul_one, one_mul, mul_comm] using
    (Real.hasDerivAt_exp (k*t)).comp t ((hasDerivAt_id t).const_mul k)

private theorem cut_complement (x : ℝ) (f : ℝ → ℝ) :
    (fun t => if x ≤ t then f t else 0) =
      fun t => f t - (if t < x then f t else 0) := by
  funext t
  by_cases h : t < x
  · simp only [if_pos h, if_neg (not_le.mpr h), sub_self]
  · simp only [if_neg h, if_pos (le_of_not_gt h), sub_zero]

private theorem cut_integrable (x : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (R Y : ℝ) :
    IntervalIntegrable (fun t => if x ≤ t then f t else 0) volume R Y := by
  rw [cut_complement]
  exact (hf.intervalIntegrable R Y).sub (FiniteStrictTail.intervalIntegrable_strict_cut f hf R Y x)

private theorem count_integrable (s : Finset ι) (y : ι → ℝ) (f : ℝ → ℝ)
    (hf : Continuous f) (R Y : ℝ) :
    IntervalIntegrable (fun t => count s y t * f t) volume R Y := by
  simp only [count, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  exact intervalIntegrable_iff.mpr (integrable_finsetSum s
    (fun i _ => (cut_integrable (y i) f hf R Y).def'))

/-- Finite layer cake with the atom at the upper endpoint included. -/
theorem sum_exp_neg_eq_layerCake (s : Finset ι) (y : ι → ℝ) (R Y a : ℝ)
    (hRY : R ≤ Y) (hy : ∀ i ∈ s, y i ∈ Icc R Y) :
    (∑ i ∈ s, Real.exp (-a*y i)) = Real.exp (-a*Y) * count s y Y +
      ∫ t in R..Y, count s y t * (a * Real.exp (-a*t)) := by
  let f := fun t : ℝ => a * Real.exp (-a*t)
  let g := fun t : ℝ => -Real.exp (-a*t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg (t : ℝ) : HasDerivAt g (f t) t := by
    simpa only [g, f, Pi.neg_def, neg_mul, neg_neg] using! (exp_linear_deriv (-a) t).neg
  have hsingle (i : ι) (hi : i ∈ s) :
      (∫ t in R..Y, if y i ≤ t then f t else 0) = Real.exp (-a*y i) - Real.exp (-a*Y) := by
    have h := hy i hi
    rw [cut_complement, intervalIntegral.integral_sub (hf.intervalIntegrable R Y)
      (FiniteStrictTail.intervalIntegrable_strict_cut f hf R Y (y i)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hf.intervalIntegrable R Y),
      FiniteStrictTail.integral_strict_cut g f hf hg R Y (y i) hRY h.2]
    by_cases hr : R < y i
    · rw [if_pos hr]; dsimp [g]; ring
    · have he : y i = R := le_antisymm (le_of_not_gt hr) h.1
      rw [if_neg hr, he]; dsimp [g]; ring
  change _ = Real.exp (-a*Y) * count s y Y + ∫ t in R..Y, count s y t * f t
  simp only [count, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [intervalIntegral.integral_finsetSum (fun i _ => cut_integrable (y i) f hf R Y),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hsingle i hi, if_pos (hy i hi).2]
  ring

/-- An exponential count of slope c gives the exact coefficient a/(a-c) and
the localized factor exp(-(a-c)R) for a strictly larger weight a. -/
theorem sum_exp_neg_le (s : Finset ι) (y : ι → ℝ) {a c C R : ℝ}
    (hc : 0 ≤ c) (hca : c < a) (hC : 0 ≤ C)
    (hy : ∀ i ∈ s, R ≤ y i)
    (hcount : ∀ t, R ≤ t → (∑ i ∈ s, if y i ≤ t then (1 : ℝ) else 0) ≤
      C * Real.exp (c*t)) :
    (∑ i ∈ s, Real.exp (-a*y i)) ≤ C*(a/(a-c))*Real.exp (-(a-c)*R) := by
  classical
  let Y := R + ∑ i ∈ s, (y i - R)
  have hp (i : ι) (hi : i ∈ s) : 0 ≤ y i - R := sub_nonneg.mpr (hy i hi)
  have hRY : R ≤ Y := le_add_of_nonneg_right (Finset.sum_nonneg hp)
  have hupper (i : ι) (hi : i ∈ s) : y i ≤ Y := by
    have h := Finset.single_le_sum (f := fun j => y j - R) hp hi
    dsimp [Y]; linarith only [h]
  let f := fun t : ℝ => a * Real.exp (-a*t)
  let B := C * (a / (a - c))
  let G := fun t : ℝ => -B * Real.exp (-(a-c)*t)
  let K := fun t : ℝ => C*a * Real.exp (-(a-c)*t)
  have hpos := sub_pos.mpr hca
  have ha := hc.trans_lt hca
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hG (t : ℝ) : HasDerivAt G (K t) t := by
    have he : (-B) * (-(a-c) * Real.exp (-(a-c)*t)) = K t := by
      dsimp only [B, K]
      field_simp [hpos.ne'] <;> ring
    rw [← he]
    exact (exp_linear_deriv (-(a-c)) t).const_mul (-B)
  have hex (t : ℝ) : Real.exp (c*t) * Real.exp (-a*t) = Real.exp (-(a-c)*t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hint : (∫ t in R..Y, count s y t * f t) ≤ G Y - G R := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
      (hK.intervalIntegrable R Y)]
    apply intervalIntegral.integral_mono_on hRY (count_integrable s y f hf R Y)
      (hK.intervalIntegrable R Y)
    intro t ht
    have hfpos : 0 ≤ f t := mul_nonneg ha.le (Real.exp_pos _).le
    calc
      _ ≤ C * Real.exp (c*t) * f t := mul_le_mul_of_nonneg_right (hcount t ht.1) hfpos
      _ = C*a*(Real.exp (c*t)*Real.exp (-a*t)) := by dsimp [f]; ring
      _ = K t := by rw [hex]
  have hbase : Real.exp (-a*Y) * count s y Y ≤ B * Real.exp (-(a-c)*Y) := by
    have hCB : C ≤ B := le_mul_of_one_le_right hC ((one_le_div hpos).mpr (by linarith))
    calc
      _ ≤ Real.exp (-a*Y) * (C * Real.exp (c*Y)) :=
        mul_le_mul_of_nonneg_left (hcount Y hRY) (Real.exp_pos _).le
      _ = C * (Real.exp (c*Y) * Real.exp (-a*Y)) := by ring
      _ ≤ B * Real.exp (-(a-c)*Y) := by
        rw [hex]
        exact mul_le_mul_of_nonneg_right hCB (Real.exp_pos _).le
  rw [sum_exp_neg_eq_layerCake s y R Y a hRY (fun i hi => ⟨hy i hi, hupper i hi⟩)]
  change Real.exp (-a*Y) * count s y Y + (∫ t in R..Y, count s y t * f t) ≤ B * _
  dsimp only [G] at hint
  linarith only [hbase, hint]

end RiemannResearch.Analysis.FiniteEdgeMass
