/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GapBernsteinTransfer
import RiemannResearch.Analysis.ActualGapLaplaceBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp

/-! # From a geometric table to bounded Lipschitz tests on the original gaps

The decoder clips the logarithm at R. The two physical tails enter
separately from the exterior of the geometric table.
-/

noncomputable section
open MeasureTheory Set Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.GapLaplace
open ActualInfinitePrimeTorus ActualZeroOrdinate GapBlockEquicontinuity SinePalmJointGap

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def boxTail (μ : ProbabilityMeasure Plane) (R : ℝ) : ℝ :=
  (μ : Measure Plane).real {x | ¬ (x 0 ∈ Icc 0 R ∧ x 1 ∈ Icc 0 R)}

theorem palm_boxTail {Q : ProbabilityMeasure (ℤ → ℝ)} (hQ : TwoSidedSinePalm Q)
    {R : ℝ} (hR : 0 ≤ R) : boxTail (palm Q) R = 1 - jointGapCDF R R := by
  rw [← palm_square hQ hR, ← probReal_compl_eq_one_sub (by measurability)]
  apply measureReal_congr
  filter_upwards [palm_positive hQ] with x hx
  apply propext
  change (¬(x 0 ∈ Icc 0 R ∧ x 1 ∈ Icc 0 R)) ↔ ¬(x 0 ≤ R ∧ x 1 ≤ R)
  simp only [mem_Icc, hx.1.le, hx.2.le, true_and]

theorem actual_boxTail {T R : ℝ} (ht : 1 ≤ T) (hn : 0 < Ncount 0 T - 2)
    (hR : 0 < R) : boxTail (unfoldedBlockLaw T 2) R ≤ 2 * coefficient 2 T / R := by
  let S := {x : Plane | ¬ (x 0 ∈ Icc 0 R ∧ x 1 ∈ Icc 0 R)}
  have hs : MeasurableSet S := by unfold S; measurability
  let m := Ncount 0 T - 2
  let L := Real.log T / (2 * Real.pi)
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg ht) (by positivity)
  have hm : 0 < (m : ℝ) := by exact_mod_cast hn
  rw [boxTail, ← integral_indicator_one hs, unfoldedBlockLaw, integral_rankLaw hn,
    smul_eq_mul, le_div_iff₀ hR, mul_assoc, Finset.sum_mul]
  calc
    _ ≤ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
        (L * cutoffGap T (j + 0) + L * cutoffGap T (j + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
      apply Finset.sum_le_sum
      intro j _
      have ha := mul_nonneg hL (cutoffGap_nonneg T (j + 0))
      have hb := mul_nonneg hL (cutoffGap_nonneg T (j + 1))
      rw [Set.indicator_apply]
      split_ifs with h
      · change ¬ (L * cutoffGap T (j + 0) ∈ Icc 0 R ∧ L * cutoffGap T (j + 1) ∈ Icc 0 R) at h
        rw [Pi.one_apply, one_mul]
        exact le_of_not_gt fun hh => h ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩⟩
      · rw [zero_mul]; exact add_nonneg ha hb
    _ ≤ (m : ℝ)⁻¹ * (L * T + L * T) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (shifted ht m 0) hL)
        (mul_le_mul_of_nonneg_left (shifted ht m 1) hL)) (inv_nonneg.mpr hm.le)
    _ = _ := by change _ = 2 * (L * T / (m : ℝ)); ring

def decode (R u : ℝ) := -Real.log (max u (Real.exp (-R)))

private theorem log_diff {a b R : ℝ} (ha : Real.exp (-R) ≤ a) (hb : Real.exp (-R) ≤ b) :
    Real.log a - Real.log b ≤ Real.exp R * |a - b| := by
  have ha' := (Real.exp_pos _).trans_le ha
  have hb' := (Real.exp_pos _).trans_le hb
  rw [← Real.log_div ha'.ne' hb'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
  rw [div_sub_one hb'.ne', div_eq_mul_inv, mul_comm (Real.exp R)]
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hb'.le))
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa [Real.exp_neg] using one_div_le_one_div_of_le (Real.exp_pos _) hb

theorem decode_error {x R : ℝ} (hx : x ∈ Icc 0 R) (u : ℝ) :
    |x - decode R u| ≤ Real.exp R * |decay x - u| := by
  have hx' : Real.exp (-R) ≤ decay x := by
    rw [decay, max_eq_left hx.1]
    exact Real.exp_le_exp.mpr (neg_le_neg hx.2)
  have hlog : Real.log (decay x) = -x := by rw [decay, Real.log_exp, max_eq_left hx.1]
  have hdist : |decay x - max u (Real.exp (-R))| ≤ |decay x - u| := by
    rcases le_total (Real.exp (-R)) u with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr hx')]
      exact (sub_le_sub le_rfl h).trans (le_abs_self _)
  apply le_trans _ (mul_le_mul_of_nonneg_left hdist (Real.exp_pos _).le)
  have h := log_diff hx' (le_max_right u _)
  have g := log_diff (le_max_right u _) hx'
  rw [hlog] at h
  rw [hlog, abs_sub_comm (max _ _) _] at g
  rw [decode, abs_le]
  constructor <;> linarith

def grid (R : ℝ) (f : Plane → ℝ) (d : ℕ) (i j : Fin (d + 1)) : ℝ :=
  f (gapPairVector (decode R (bernstein.z i)) (decode R (bernstein.z j)))

private theorem grid_error (μ : ProbabilityMeasure Plane) (R : ℝ) {d : ℕ}
    (hd : d ≠ 0) {r : ℝ} (hr : 0 < r) (f : Plane → ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x y, |f x - f y| ≤ L * (|x 0 - y 0| + |x 1 - y 1|)) :
    |(∫ x, f x ∂(μ : Measure Plane)) -
      (∫ x, approx d (grid R f d) x ∂(μ : Measure Plane))| ≤
      2 * boxTail μ R + L * Real.exp R * (2 * variationCost d r) := by
  let S := {x : Plane | ¬ (x 0 ∈ Icc 0 R ∧ x 1 ∈ Icc 0 R)}
  have hs : MeasurableSet S := by unfold S; measurability
  have hi : Integrable f (μ : Measure Plane) :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  let C := L * Real.exp R * (2 * variationCost d r)
  have ht : Integrable (fun x => 2 * S.indicator (1 : Plane → ℝ) x + C)
      (μ : Measure Plane) :=
    (((integrable_const (1 : ℝ)).indicator hs).const_mul 2).add (integrable_const C)
  rw [← integral_sub hi (approx_int _ _ _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ht ?_).trans ?_
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    apply approx_pointwise hd hr x _ (mul_nonneg hL (Real.exp_pos _).le)
    intro i j
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, Pi.one_apply, mul_one]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans (by norm_num))
    rw [indicator_of_notMem h, mul_zero, zero_add, mul_assoc]
    have hx : x 0 ∈ Icc 0 R ∧ x 1 ∈ Icc 0 R := not_not.mp h
    unfold grid
    refine (hl x _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [mul_add]
    exact add_le_add (decode_error hx.1 _) (decode_error hx.2 _)
  · have hI : Integrable (S.indicator (1 : Plane → ℝ)) (μ : Measure Plane) :=
      (integrable_const (1 : ℝ)).indicator hs
    rw [integral_add (hI.const_mul 2) (integrable_const C), integral_const_mul,
      integral_indicator_one hs, integral_const]
    simp [boxTail, C, S]

/-- Uniform in all bounded Lipschitz tests with the specified bounds.
Use L=1 for bounded-Lipschitz distance, or L=‖t‖ for Fourier tests. -/
theorem bounded_lipschitz (μ ν : ProbabilityMeasure Plane) (K : ℕ) (R : ℝ)
    {d : ℕ} (hd : d ≠ 0) {r : ℝ} (hr : 0 < r) (f : Plane → ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x y, |f x - f y| ≤ L * (|x 0 - y 0| + |x 1 - y 1|)) :
    |(∫ x, f x ∂(ν : Measure Plane)) - ∫ x, f x ∂(μ : Measure Plane)| ≤
      9 ^ d * certificate μ ν K + 2 * (boxTail μ R + boxTail ν R) +
        L * (4 * Real.exp R * variationCost d r) := by
  refine (approx_transfer μ ν K d (grid R f d) (fun i j => hb _) f _ _
    (grid_error μ R hd hr f hf hb hL hl) (grid_error ν R hd hr f hf hb hL hl)).trans_eq ?_
  ring

end RiemannResearch.Analysis.GapLaplace
