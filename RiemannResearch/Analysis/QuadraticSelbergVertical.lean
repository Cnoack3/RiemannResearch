/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergDecay
import RiemannResearch.Analysis.QuadraticSelbergIntegral
import RiemannResearch.Analysis.QuadraticSelbergRectangle
import RiemannResearch.Analysis.QuadraticSelbergGrowth
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Absolute integrability on the two vertical sides of the dyadic contour

The same majorant works across the strip at large absolute heights.
The constant may depend on the left edge a and on Y.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- The growth of ζ''/ζ together with the decay of the Mellin weight
gives a common majorant at both positive and negative heights. -/
theorem strip_log_bound (rh : RiemannHypothesis) (Y : ℝ) {a : ℝ}
    (ha : 1 / 2 < a) (ha' : a < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ σ ∈ Icc a 2, ∀ t : ℝ, 3 ≤ |t| →
      ‖integrand Y ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        B * (Real.log |t| ^ 2 / |t| ^ 2) := by
  obtain ⟨C, hC, hq⟩ := quotient_bound rh ha ha'
  refine ⟨C * (Real.exp (2 * |Y|) * 22), by positivity, ?_⟩
  intro σ hσ t ht
  have hp : 0 < |t| := by linarith
  have hD : (1 + t ^ 2)⁻¹ ≤ (|t| ^ 2)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by rw [sq_abs]; linarith)
  rw [integrand, norm_mul]
  apply (mul_le_mul (hq σ t hσ.1 hσ.2 ht)
    (vertical_bound Y (ha.le.trans hσ.1) hσ.2 (by linarith : 1 ≤ |t|))
    (norm_nonneg _) (by positivity)).trans
  calc
    _ ≤ (C * Real.log |t| ^ 2) * ((Real.exp (2 * |Y|) * 22) * (|t| ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

private theorem log_tail {t : ℝ} (ht : 3 ≤ |t|) :
    Real.log |t| ^ 2 / |t| ^ 2 ≤ 64 * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
  let x := 1 + ‖t‖
  have hx : 0 < x := by unfold x; positivity
  have hp : 0 < |t| := by linarith
  have htx : |t| ≤ x := by unfold x; rw [Real.norm_eq_abs]; linarith
  have hxt : x ≤ 2 * |t| := by unfold x; rw [Real.norm_eq_abs]; linarith
  have hb := (Real.log_le_log hp htx).trans (Real.log_le_rpow_div hx.le
    (by norm_num : (0 : ℝ) < 1 / 4))
  have hs : Real.log |t| ^ 2 ≤ 16 * x ^ (1 / 2 : ℝ) := by
    have he : x ^ (1 / 2 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [sq, ← Real.rpow_add hx]
      norm_num
    rw [he]
    exact (pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ |t|)) hb 2).trans_eq (by ring)
  have hu : x ^ 2 / |t| ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ hx.le hxt 2).trans_eq (by ring)
  have he : x ^ (1 / 2 : ℝ) = x ^ (-(3 / 2 : ℝ)) * x ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hx]
    norm_num
  calc
    _ ≤ 16 * x ^ (1 / 2 : ℝ) / |t| ^ 2 := div_le_div_of_nonneg_right hs (by positivity)
    _ = 16 * x ^ (-(3 / 2 : ℝ)) * (x ^ 2 / |t| ^ 2) := by rw [he]; ring
    _ ≤ 16 * x ^ (-(3 / 2 : ℝ)) * 4 := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by unfold x; ring

private theorem integrable_log_tail {f : ℝ → ℂ} (hf : Continuous f) {B : ℝ}
    (hB : 0 < B) (hbound : ∀ t : ℝ, 3 ≤ |t| → ‖f t‖ ≤ B * (Real.log |t| ^ 2 / |t| ^ 2)) :
    Integrable f := by
  have hm : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  have hc : IntegrableOn f (Icc (-3) 3) := hf.continuousOn.integrableOn_Icc
  have ht : IntegrableOn f (Icc (-3) 3)ᶜ := by
    refine ((hm.const_mul (B * 64)).integrableOn).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t h
    have hgt : 3 ≤ |t| := le_of_not_ge (fun hh => h (abs_le.mp hh))
    exact ((hbound t hgt).trans (mul_le_mul_of_nonneg_left (log_tail hgt) hB.le)).trans_eq
      (mul_assoc _ _ _).symm
  simpa only [union_compl_self, integrableOn_univ] using hc.union ht

private theorem vertical_strip (rh : RiemannHypothesis) (Y : ℝ) {a σ : ℝ}
    (ha : 1 / 2 < a) (ha' : a < 1) (hσ : σ ∈ Icc a 2) (h1 : σ ≠ 1) :
    Integrable (fun t : ℝ => integrand Y ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨B, hB, hb⟩ := strip_log_bound rh Y ha ha'
  refine integrable_log_tail ?_ hB (hb σ hσ)
  apply continuous_iff_continuousAt.mpr
  intro t
  let z (x : ℝ) := (σ : ℂ) + (x : ℂ) * Complex.I
  have hzr : (z t).re = σ := by simp [z]
  have hzt : z t ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hzr
    exact h1 hzr.symm
  have hm : AnalyticAt ℂ (integrand Y) (z t) :=
    mellin_analytic rh Y (hzr.symm ▸ ha.trans_le hσ.1) hzt
  exact hm.continuousAt.comp (f := z) (by unfold z; fun_prop)

theorem vertical_L1 (rh : RiemannHypothesis) (Y : ℝ) {a : ℝ}
    (ha : 1 / 2 < a) (ha' : a < 1) :
    Integrable (fun t : ℝ => integrand Y ((a : ℂ) + (t : ℂ) * Complex.I)) :=
  vertical_strip rh Y ha ha' ⟨le_rfl, by linarith⟩ ha'.ne

theorem vertical_right_L1 (rh : RiemannHypothesis) (Y : ℝ) :
    Integrable (fun t : ℝ => integrand Y ((2 : ℂ) + (t : ℂ) * Complex.I)) := by
  simpa only [Complex.ofReal_ofNat] using vertical_strip rh Y (a := 3 / 4) (σ := 2)
    (by norm_num) (by norm_num) (by constructor <;> norm_num) (by norm_num)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.vertical_L1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vertical_L1

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.vertical_right_L1' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vertical_right_L1

end RiemannResearch.Analysis.QuadraticSelbergWindow
