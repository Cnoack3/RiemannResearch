/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import RiemannResearch.RH.WeilExplicitFormula.FromPNTPlus.ResidueCalcOnRectangles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Vertical shifts allowing logarithmic losses in the Selberg contour

This extends the argument of VerticalResidueShift to an arbitrary uniform
strip majorant tending to zero. The rectangle integrals themselves may also
vary with height. In particular the horizontal sides allow log² T / T².
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Complex

/-- The normalized rectangle integral converges to the difference of vertical
integrals whenever the strip has a common decaying majorant at large heights. -/
theorem tendsto_rectangleIntegral'_of_strip_majorant
    {f : ℂ → ℂ} {a b T₀ : ℝ} {M : ℝ → ℝ} (hab : a ≤ b)
    (ha : Integrable (fun t : ℝ => f ((a : ℂ) + t * I)))
    (hb : Integrable (fun t : ℝ => f ((b : ℂ) + t * I)))
    (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ r ∈ Icc a b, ∀ t : ℝ, T₀ ≤ |t| →
      ‖f ((r : ℂ) + t * I)‖ ≤ M |t|) :
    Tendsto (fun T : ℝ => RectangleIntegral' f ((a : ℂ) - T * I) ((b : ℂ) + T * I)) atTop
      (𝓝 ((1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, f ((b : ℂ) + t * I)) -
          (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, f ((a : ℂ) + t * I)))) := by
  have hH (T : ℝ) (ht : T₀ ≤ |T|) :
      ‖HIntegral f a b T‖ ≤ M |T| * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
      hbound r (by simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hr) T ht
  have hlim : Tendsto (fun T => M T * |b - a|) atTop (𝓝 0) := by
    simpa using hM.mul_const |b - a|
  have hs (g : ℝ → ℝ) (hg : ∀ᶠ T in atTop, |g T| = T) :
      Tendsto (fun T => HIntegral f a b (g T)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hg, eventually_ge_atTop T₀] with T he ht
    simpa only [he] using hH (g T) (he.symm ▸ ht)
  have hp := hs (fun T => T) ((eventually_ge_atTop 0).mono fun _ => abs_of_nonneg)
  have hn := hs (fun T => -T)
    ((eventually_ge_atTop 0).mono fun T hT => (abs_neg T).trans (abs_of_nonneg hT))
  have va := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have vb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have h := (((hn.sub hp).add (vb.const_mul I)).sub (va.const_mul I)).const_mul
    (2 * (Real.pi : ℂ) * I)⁻¹
  have he (x y : ℂ) : (2 * (Real.pi : ℂ) * I)⁻¹ * (I * x - I * y) =
      (1 / (2 * (Real.pi : ℂ))) * x - (1 / (2 * (Real.pi : ℂ))) * y := by
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simp only [sub_self, zero_add, he] at h
  apply h.congr'
  filter_upwards with T
  simp [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]

/-- The squared logarithm loss allowed by the Mellin kernel on fixed
strips separated from the critical line. -/
theorem mellin_vertical_eq_of_rectangle_of_log_sq_tail
    {f : ℂ → ℂ} {a b B T₀ : ℝ} {R : ℂ} (hab : a ≤ b)
    (ha : Integrable (fun t : ℝ => f ((a : ℂ) + t * I)))
    (hb : Integrable (fun t : ℝ => f ((b : ℂ) + t * I)))
    (hbound : ∀ r ∈ Icc a b, ∀ t : ℝ, T₀ ≤ |t| →
      ‖f ((r : ℂ) + t * I)‖ ≤ B * (Real.log |t| ^ 2 / |t| ^ 2))
    (hrect : ∀ᶠ T : ℝ in atTop,
      RectangleIntegral' f ((a : ℂ) - T * I) ((b : ℂ) + T * I) = R) :
    (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, f ((b : ℂ) + t * I)) =
      R + (1 / (2 * (Real.pi : ℂ))) * (∫ t : ℝ, f ((a : ℂ) + t * I)) := by
  have hM : Tendsto (fun T : ℝ => B * (Real.log T ^ 2 / T ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, mul_zero] using
      (Real.tendsto_pow_log_div_pow_atTop 2 2 (by norm_num)).const_mul B
  have h := tendsto_rectangleIntegral'_of_strip_majorant hab ha hb hM hbound
  exact sub_eq_iff_eq_add.mp (tendsto_nhds_unique h
    (tendsto_const_nhds.congr' (hrect.mono fun _ he => he.symm)))

/-- info: 'Complex.mellin_vertical_eq_of_rectangle_of_log_sq_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mellin_vertical_eq_of_rectangle_of_log_sq_tail

end Complex
