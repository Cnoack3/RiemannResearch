/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# The logarithmic cost of a quartic detector under weak square tails

Layer cake with the variable ‖F‖² leaves the kernel 2/(1+t²).
The elementary half-line integral gives the constant π. The detector application
uses the gap and smoothed Perron shift in `INGHAM_DYADIC_ONE_LOG_20261125.md`.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace RiemannResearch.Analysis

/-- A weak square-tail coefficient controls the full logarithmic fourth-power cost.
There is no finiteness assumption on the underlying measure. -/
theorem lintegral_quartic_log_of_weak_square_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {F : α → ℂ} (hF : AEMeasurable F μ) {A : ℝ} (hA : 0 ≤ A)
    (htail : ∀ z : ℝ, 0 < z → μ {w | z < ‖F w‖} ≤ ENNReal.ofReal (A / z ^ 2)) :
    ∫⁻ w, ENNReal.ofReal (Real.log (1 + ‖F w‖ ^ 4)) ∂μ ≤ ENNReal.ofReal (Real.pi * A) := by
  let g : ℝ → ℝ := fun t => 2 * (t / (1 + t ^ 2))
  have hcont : Continuous g := by
    dsimp [g]
    exact continuous_const.mul (continuous_id.div (by fun_prop) (fun t => by positivity))
  have hprim (z : ℝ) : (∫ t in 0..z, g t) = Real.log (1 + z ^ 2) := by
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.log (1 + y ^ 2)) (g x) x := by
      convert (((hasDerivAt_pow 2 x).const_add (1 : ℝ)).log (by dsimp; positivity)) using 1 <;>
        dsimp [g] <;> ring
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hcont.intervalIntegrable 0 z))
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    dsimp [g]
    positivity
  have hweak (t : ℝ) (ht : 0 < t) :
      μ {w | t < ‖F w‖ ^ 2} ≤ ENNReal.ofReal (A / t) := by
    have hsub : {w | t < ‖F w‖ ^ 2} ⊆ {w | Real.sqrt t < ‖F w‖} := by
      intro w hw
      change t < ‖F w‖ ^ 2 at hw
      change Real.sqrt t < ‖F w‖
      by_contra! h
      exact (not_le_of_gt hw) ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt ht.le))
    simpa only [Real.sq_sqrt ht.le] using
      (measure_mono hsub).trans (htail (Real.sqrt t) (Real.sqrt_pos.2 ht))
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul (f := fun w => ‖F w‖ ^ 2)
    (g := g) μ (.of_forall fun _ => sq_nonneg _) (by fun_prop)
    (fun t _ => hcont.intervalIntegrable 0 t) hnn
  have hkernel : IntegrableOn (fun t : ℝ => (2 * A) * (1 + t ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul (2 * A)).integrableOn
  have hkernel_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => (2 * A) * (1 + t ^ 2)⁻¹) :=
    .of_forall fun t => by dsimp; positivity
  calc
    _ = ∫⁻ w, ENNReal.ofReal (∫ t in 0..‖F w‖ ^ 2, g t) ∂μ := by
      apply lintegral_congr
      intro w
      rw [hprim, ← pow_mul]
    _ = _ := hlayer
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((2 * A) * (1 + t ^ 2)⁻¹) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      calc
        _ ≤ ENNReal.ofReal (A / t) * ENNReal.ofReal (g t) :=
          mul_le_mul (hweak t ht') le_rfl zero_le zero_le
        _ = _ := by
          rw [← ENNReal.ofReal_mul (div_nonneg hA ht'.le)]
          congr 1
          dsimp [g]
          field_simp [ht'.ne']
    _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), (2 * A) * (1 + t ^ 2)⁻¹) :=
      (ofReal_integral_eq_lintegral_ofReal hkernel hkernel_nn).symm
    _ = _ := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
      congr 1
      ring

/-- Real integral version for the quartic detector majorant. -/
theorem integral_quartic_log_of_weak_square_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {F : α → ℂ} (hF : AEMeasurable F μ) {A : ℝ} (hA : 0 ≤ A)
    (htail : ∀ z : ℝ, 0 < z → μ {w | z < ‖F w‖} ≤ ENNReal.ofReal (A / z ^ 2)) :
    ∫ w, Real.log (1 + ‖F w‖ ^ 4) ∂μ ≤ Real.pi * A := by
  have h := lintegral_quartic_log_of_weak_square_tail μ hF hA htail
  have hm : AEMeasurable (fun w => Real.log (1 + ‖F w‖ ^ 4)) μ := by fun_prop
  have hnn : 0 ≤ᵐ[μ] (fun w => Real.log (1 + ‖F w‖ ^ 4)) :=
    .of_forall fun w => Real.log_nonneg (by nlinarith [sq_nonneg (‖F w‖ ^ 2)])
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hA)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- An integrable large-amplitude remainder can be paid for linearly.
The weak-square part is kept at its original amplitude. -/
theorem quartic_log_add_le (z w : ℂ) :
    Real.log (1 + ‖z + w‖ ^ 4) ≤ Real.log (1 + ‖z‖ ^ 4) + 4 * ‖w‖ := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t ^ 4)
  let D : ℝ → ℝ := fun t => 4 * t ^ 3 / (1 + t ^ 4)
  have hder (t : ℝ) : HasDerivAt f (D t) t := by
    convert (((hasDerivAt_pow 4 t).const_add (1 : ℝ)).log (by dsimp; positivity)) using 1 <;>
      dsimp [f, D]
  have hb (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖D t‖ ≤ 4 := by
    have ht0 : 0 ≤ t := ht
    have h3 : t ^ 3 ≤ 1 + t ^ 4 := by
      by_cases h : t ≤ 1
      · have hh := pow_le_pow_left₀ ht0 h 3
        norm_num at hh
        linarith [show 0 ≤ t ^ 4 by positivity]
      · have hh : 0 ≤ t ^ 3 * (t - 1) := mul_nonneg (by positivity) (by linarith)
        nlinarith only [hh]
    dsimp [D]
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := D) (fun t (_ : t ∈ Ici (0 : ℝ)) => (hder t).hasDerivWithinAt)
    hb (convex_Ici (0 : ℝ)) (show ‖z‖ ∈ Ici (0 : ℝ) from norm_nonneg _)
    (show ‖z + w‖ ∈ Ici (0 : ℝ) from norm_nonneg _)
  have hd : ‖‖z + w‖ - ‖z‖‖ ≤ ‖w‖ := by
    rw [Real.norm_eq_abs]
    simpa using abs_norm_sub_norm_le (z + w) z
  have hleft : f ‖z + w‖ - f ‖z‖ ≤ ‖f ‖z + w‖ - f ‖z‖‖ := le_abs_self _
  change f ‖z + w‖ ≤ f ‖z‖ + 4 * ‖w‖
  linarith

end RiemannResearch.Analysis
