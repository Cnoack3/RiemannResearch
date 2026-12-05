/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/

import RiemannResearch.Analysis.GapResolvent
import RiemannResearch.Analysis.SineGaussianMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A compact cosine band for the regularized inverse-square gap test

The normalized sine two-point determinant divided by squared separation is
the cosine transform of a cubic window. A dyadic double-angle iteration
gives the sharp rational majorant of sinc² needed for comparison with the
resolvent. The matched model expectations have the same limit for every
probability law with bounded regularized inverse-square moments.

The sine pair density is the model in Arias de Reyna and Rodgers,
https://arxiv.org/abs/2311.13441. The kernel comparison and window
calculation below are deterministic.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.SineGapResolventBand

private theorem sinc_double (y : ℝ) : Real.sinc (2 * y) = Real.sinc y * Real.cos y := by
  by_cases h : y = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) h), Real.sinc_of_ne_zero h, Real.sin_two_mul]
  field_simp

private theorem mul_sinc (y : ℝ) : y * Real.sinc y = Real.sin y := by
  by_cases h : y = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h]
  field_simp

private theorem dyadic_sinc (m : ℕ) (x : ℝ) :
    (1 + (1 - (1 / 4 : ℝ) ^ m) * x ^ 2 / 3) * Real.sinc x ^ 2 ≤ 1 := by
  induction m generalizing x with
  | zero =>
    have h := Real.abs_sinc_le_one x
    simp only [pow_zero, sub_self, zero_mul, zero_div, add_zero, one_mul]
    nlinarith [abs_nonneg (Real.sinc x), sq_abs (Real.sinc x)]
  | succ m ih =>
    let y := x / 2
    have hy : x = 2 * y := by dsimp [y]; ring
    have hh := mul_le_mul_of_nonneg_right (ih y) (sq_nonneg (Real.cos y))
    have ht := Real.sin_sq_add_cos_sq y
    have hsin : y ^ 2 * Real.sinc y ^ 2 = Real.sin y ^ 2 := by rw [← mul_pow, mul_sinc]
    rw [hy, sinc_double, pow_succ (1 / 4 : ℝ) m]
    calc
      _ = (1 + (1 - (1 / 4 : ℝ) ^ m) * y ^ 2 / 3) * Real.sinc y ^ 2 * Real.cos y ^ 2 +
          (y ^ 2 * Real.sinc y ^ 2) * Real.cos y ^ 2 := by ring
      _ ≤ 1 * Real.cos y ^ 2 + Real.sin y ^ 2 := by
        rw [hsin]
        exact add_le_add hh
          (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg (Real.sin y)]))
      _ = 1 := by linarith only [ht]

/-- The coefficient 1/3 agrees with the quadratic expansion at the origin. -/
theorem sinc_sq_rational_bound (x : ℝ) : (1 + x ^ 2 / 3) * Real.sinc x ^ 2 ≤ 1 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ)<1)
  have hu := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul_const (x ^ 2)
  have ht := ((hu.div_const 3).const_add 1).mul_const (Real.sinc x ^ 2)
  simp only [sub_zero, one_mul] at ht
  exact le_of_tendsto ht (.of_forall fun m => dyadic_sinc m x)

def band (x : ℝ) : ℝ := if x = 0 then 1 else 3 * (1 - Real.sinc x ^ 2) / x ^ 2

@[simp] theorem band_zero : band 0 = 1 := by simp [band]

theorem band_bounds (x : ℝ) : 1 / (1 + x ^ 2 / 3) ≤ band x ∧ band x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [band, if_neg hx]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero hx)]
    nlinarith only [sinc_sq_rational_bound x]
  · rw [div_le_one (sq_pos_of_ne_zero hx)]
    linarith only [GaussianGapTests.one_sub_sinc_sq_le x]

theorem band_nonneg (x : ℝ) : 0 ≤ band x :=
  (by positivity : 0 ≤ 1 / (1 + x ^ 2 / 3)).trans (band_bounds x).1

theorem sq_mul_band (x : ℝ) : x ^ 2 * band x = 3 * (1 - Real.sinc x ^ 2) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [band, if_neg hx]
  field_simp

private def primitive (a t : ℝ) :=
  (4 * (a ^ 3 * (1 - t) ^ 3 * Real.sin (a * t) - 3 * a ^ 2 * (1 - t) ^ 2 * Real.cos (a * t) -
    6 * a * (1 - t) * Real.sin (a * t) + 6 * Real.cos (a * t))) / a ^ 4

private theorem primitive_deriv {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (primitive a) (4 * (1 - t) ^ 3 * Real.cos (a * t)) t := by
  have hu := (hasDerivAt_id' t).const_sub 1
  have hs := ((hasDerivAt_id' t).const_mul a).sin
  have hc := ((hasDerivAt_id' t).const_mul a).cos
  have h₁ := ((hu.pow 3).const_mul (a ^ 3)).mul hs
  have h₂ := ((hu.pow 2).const_mul (3 * a ^ 2)).mul hc
  have h₃ := (hu.const_mul (6 * a)).mul hs
  have h := ((((h₁.sub h₂).sub h₃).add (hc.const_mul 6)).const_mul 4).div_const (a ^ 4)
  convert h using 1 <;> first | rfl | (dsimp; field_simp; ring)

/-- Exact cosine transform. With x = sqrt(3n) g, angular frequencies
range from zero to sqrt(12n) in the unfolded gap g. -/
theorem band_eq_cosine (x : ℝ) :
    band x = ∫ t in (0 : ℝ)..1, 4 * (1 - t) ^ 3 * Real.cos (2 * x * t) := by
  have hc : Continuous (fun t : ℝ => 4 * (1 - t) ^ 3 * Real.cos (2 * x * t)) := by fun_prop
  by_cases hx : x = 0
  · subst x
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => -(1 - t) ^ 4)
        (4 * (1 - t) ^ 3 * Real.cos (2 * 0 * t)) t := by
      convert (((hasDerivAt_id' t).const_sub 1).pow 4).neg using 1 <;> first | rfl | simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable 0 1)]
    norm_num
  have ha : 2 * x ≠ 0 := mul_ne_zero (by norm_num) hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv ha t)
    (hc.intervalIntegrable 0 1)]
  rw [band, if_neg hx, Real.sinc_of_ne_zero hx]
  simp only [primitive, mul_one, mul_zero, sub_zero, sub_self, Real.sin_zero, Real.cos_zero,
    Real.cos_two_mul]
  field_simp
  nlinarith only [Real.sin_sq_add_cos_sq x]

def scale (n : ℕ) := Real.sqrt (3 * (n : ℝ))

theorem scale_sq (n : ℕ) : scale n ^ 2 = 3 * (n : ℝ) := Real.sq_sqrt (by positivity)

def model (μ : ProbabilityMeasure ℝ) (n : ℕ) := ∫ x, (n : ℝ) * band (scale n * x) ∂μ

def energy (g : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range n, band (scale n * g j)

theorem energy_eq_cosine (g : ℕ → ℝ) (n : ℕ) :
    energy g n = ∫ t in (0 : ℝ)..1, 4 * (1 - t) ^ 3 *
      (∑ j ∈ Finset.range n, Real.cos (2 * (scale n * g j) * t)) := by
  unfold energy
  simp_rw [band_eq_cosine, Finset.mul_sum]
  symm
  apply intervalIntegral.integral_finsetSum
  intro j _
  have hc : Continuous (fun t : ℝ => 4 * (1 - t) ^ 3 * Real.cos (2 * (scale n * g j) * t)) :=
    by fun_prop
  exact hc.intervalIntegrable _ _

private theorem resolvent_le_band (n : ℕ) (x : ℝ) :
    1 / (1 + (n : ℝ) * x ^ 2) ≤ band (scale n * x) := by
  have h := (band_bounds (scale n * x)).1
  rw [mul_pow, scale_sq, show 3 * (n : ℝ) * x ^ 2 / 3 = n * x ^ 2 by ring] at h
  exact h

theorem energy_ge (g : ℕ → ℝ) (n : ℕ) : GapResolvent.energy g n ≤ energy g n :=
  Finset.sum_le_sum fun _ _ => resolvent_le_band _ _

private theorem model_integrable (μ : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => (n : ℝ) * band (scale n * x)) (μ : Measure ℝ) := by
  have hm : Measurable band := by
    unfold band
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      ((by fun_prop : Measurable (fun x : ℝ => 3 * (1 - Real.sinc x ^ 2))).div (by fun_prop))
  refine (integrable_const (n : ℝ)).mono'
    ((hm.comp (by fun_prop)).const_mul _).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (band_nonneg _))]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (band_bounds _).2

private theorem scaled_le_kernel (n k : ℕ) (hk : 0 < k) (x : ℝ) :
    n * band (scale n * x) ≤ (1 + (n : ℝ) / k) * GapResolvent.kernel k x := by
  have hp : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ht := sq_mul_band (scale n * x)
  rw [mul_pow, scale_sq] at ht
  have hu : (n : ℝ) * x ^ 2 * band (scale n * x) ≤ 1 := by
    nlinarith only [ht, sq_nonneg (Real.sinc (scale n * x))]
  have hl := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (band_bounds (scale n * x)).2
  rw [GapResolvent.kernel, ← mul_div_assoc, le_div_iff₀ (by positivity),
    show (1 + (n : ℝ) / k) * k = k + n by field_simp]
  nlinarith only [hl, mul_le_mul_of_nonneg_left hu hp.le]

theorem model_bounds (μ : ProbabilityMeasure ℝ)
    (hb : BddAbove (range (GapResolvent.model μ))) (n : ℕ) :
    GapResolvent.model μ n ≤ model μ n ∧ model μ n ≤ ⨆ k, GapResolvent.model μ k := by
  constructor
  · apply integral_mono ((GapResolvent.test n).integrable _) (model_integrable μ n)
    intro x
    change GapResolvent.kernel n x ≤ _
    simpa [GapResolvent.kernel, div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (resolvent_le_band n x) (Nat.cast_nonneg (α := ℝ) n)
  let M := ⨆ k, GapResolvent.model μ k
  have hh := ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).mul_const M
  simp only [add_zero, one_mul] at hh
  apply ge_of_tendsto hh
  filter_upwards [eventually_gt_atTop 0] with k hk
  calc
    _ ≤ ∫ x, (1 + (n : ℝ) / k) * GapResolvent.kernel k x ∂μ :=
      integral_mono (model_integrable μ n) (((GapResolvent.test k).integrable _).const_mul _)
        (scaled_le_kernel n k hk)
    _ = (1 + (n : ℝ) / k) * GapResolvent.model μ k := integral_const_mul _ _
    _ ≤ (1 + (n : ℝ) / k) * M := mul_le_mul_of_nonneg_left (le_ciSup hb k) (by positivity)

theorem model_tendsto (μ : ProbabilityMeasure ℝ) (hb : BddAbove (range (GapResolvent.model μ))) :
    Tendsto (model μ) atTop (𝓝 (⨆ k, GapResolvent.model μ k)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_atTop_ciSup (GapResolvent.model_mono μ) hb) tendsto_const_nhds
    (.of_forall fun n => (model_bounds μ hb n).1) (.of_forall fun n => (model_bounds μ hb n).2)

end RiemannResearch.Analysis.SineGapResolventBand
