/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergModes
import RiemannResearch.Analysis.QuadraticSelbergLocal
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Uniform tail control for finite sums of the dyadic Selberg modes

The absolute value of each mode is an explicit scaled Cauchy kernel.
Summability treats roots at large height. For a finite set of remaining
roots, the mass outside any interval with a unit margin tends to zero.
This step of THEOREM_CATALOG_QUADRATIC_SELBERG_20261226.md uses no RH.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private def modeMass (ρ : NontrivialZero) : ℝ := Real.exp 1 / 2 * charge ρ

private theorem modeMass_nonneg (ρ : NontrivialZero) : 0 ≤ modeMass ρ :=
  mul_nonneg (by positivity) (charge_nonneg ρ)

private theorem mode_abs {j : ℕ} (hj : 0 < j) (ρ : NontrivialZero) (t : ℝ) :
    ‖mode j ρ t‖ = modeMass ρ / Real.pi * scale j *
      (1 + (scale j * (t - ρ.val.im)) ^ 2)⁻¹ := by
  have hy := scale_pos hj
  have he : (approach j t * scale j).re = 1 := by
    rw [Complex.mul_re, approach_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    change 1 / scale j * scale j = 1
    exact div_mul_cancel₀ 1 hy.ne'
  have hd (u : ℝ) : ‖approach j u‖ ^ 2 = (1 / scale j) ^ 2 + u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, approach_re, approach_im, sq, sq]
    rfl
  simp only [mode, norm_div, norm_mul, norm_pow, Complex.norm_exp, he, hd,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, abs_of_pos Real.pi_pos,
    abs_of_nonneg (charge_nonneg ρ), modeMass, Complex.norm_ofNat]
  have hp : 0 < (1 / scale j) ^ 2 + (t - ρ.val.im) ^ 2 := by positivity
  field_simp

/-- The full mass is independent of the distance of the vertical line
from the critical line. -/
theorem integral_norm_mode {j : ℕ} (hj : 0 < j) (ρ : NontrivialZero) :
    (∫ t : ℝ, ‖mode j ρ t‖) = Real.exp 1 / 2 * charge ρ := by
  have hy := scale_pos hj
  simp_rw [mode_abs hj ρ]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ => (1 + (scale j * u) ^ 2)⁻¹) ρ.val.im,
    Measure.integral_comp_mul_left (fun u : ℝ => (1 + u ^ 2)⁻¹) (scale j),
    integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.mpr hy), smul_eq_mul]
  change _ = modeMass ρ
  field_simp

private theorem cauchy_outside {y d : ℝ} (hy : 0 < y) (hd : 1 ≤ |d|) :
    y * (1 + (y * d) ^ 2)⁻¹ ≤ 2 / y * (1 + d ^ 2)⁻¹ := by
  have h : 1 ≤ d ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hd 2
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg y)]

private theorem mode_outside {j : ℕ} (hj : 0 < j) (ρ : NontrivialZero) {U : ℝ}
    (hu : |ρ.val.im| + 1 ≤ U) :
    (∫ t in (Icc (-U) U)ᶜ, ‖mode j ρ t‖) ≤ 2 / scale j * modeMass ρ := by
  let c := modeMass ρ / Real.pi
  have hc := div_nonneg (modeMass_nonneg ρ) Real.pi_pos.le
  have hy := scale_pos hj
  let g (t : ℝ) := c * (2 / scale j) * (1 + (t - ρ.val.im) ^ 2)⁻¹
  have hg : Integrable g :=
    (integrable_inv_one_add_sq.comp_sub_right ρ.val.im).const_mul _
  calc
    _ ≤ ∫ t in (Icc (-U) U)ᶜ, g t := by
      apply setIntegral_mono_on (integrable_mode hj ρ).norm.integrableOn hg.integrableOn
        measurableSet_Icc.compl
      intro t ht
      have ht' : U < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
      have hd : 1 ≤ |t - ρ.val.im| := by
        have h := abs_add_le (t - ρ.val.im) ρ.val.im
        rw [sub_add_cancel] at h
        linarith
      rw [mode_abs hj ρ, mul_assoc]
      dsimp only [g, c]
      rw [mul_assoc (modeMass ρ / Real.pi) (2 / scale j)]
      exact mul_le_mul_of_nonneg_left (cauchy_outside hy hd) hc
    _ ≤ ∫ t : ℝ, g t := by
      apply setIntegral_le_integral hg
      exact Eventually.of_forall fun t => mul_nonneg
        (mul_nonneg hc (by positivity)) (inv_nonneg.mpr (by positivity))
    _ = _ := by
      unfold g c
      rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => (1 + u ^ 2)⁻¹) ρ.val.im,
        integral_univ_inv_one_add_sq]
      field_simp

/-- One fixed interval controls every finite choice of roots. The starting
index for the error bound can also be chosen independently of the subset. -/
theorem mode_tail_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ j in atTop, ∀ S : Finset NontrivialZero,
      (∫ t in (Icc (-U) U)ᶜ, ‖∑ ρ ∈ S, mode j ρ t‖) ≤ ε := by
  classical
  have hs : Summable modeMass := summable_charge.mul_left (Real.exp 1 / 2)
  obtain ⟨F, hF⟩ := (hs.hasSum.eventually
    (lt_mem_nhds (sub_lt_self (∑' ρ, modeMass ρ) (half_pos hε)))).exists
  let U := (∑ ρ ∈ F, |ρ.val.im|) + 1
  have hU : 0 < U := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  have ht : Tendsto scale atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  have hh : Tendsto (fun j => 2 / scale j * ∑ ρ ∈ F, modeMass ρ) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, Pi.inv_apply] using
      (ht.inv_tendsto_atTop.const_mul 2).mul_const (∑ ρ ∈ F, modeMass ρ)
  refine ⟨U, hU, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hh.eventually (gt_mem_nhds (half_pos hε))]
    with j hj hb S
  let m (ρ : NontrivialZero) := ∫ t in (Icc (-U) U)ᶜ, ‖mode j ρ t‖
  have hm (ρ : NontrivialZero) : m ρ ≤ modeMass ρ :=
    (setIntegral_le_integral (integrable_mode hj ρ).norm
      (Eventually.of_forall fun _ => norm_nonneg _)).trans_eq (integral_norm_mode hj ρ)
  have hf : F ⊆ S ∪ F := Finset.subset_union_right
  have hfar : (∑ ρ ∈ (S ∪ F) \ F, m ρ) ≤ ε / 2 := by
    apply (Finset.sum_le_sum (fun ρ _ => hm ρ)).trans
    have hl := hs.sum_le_tsum (S ∪ F) (fun ρ _ => modeMass_nonneg ρ)
    rw [← Finset.sum_sdiff hf] at hl
    change (∑' ρ, modeMass ρ) - ε / 2 < ∑ ρ ∈ F, modeMass ρ at hF
    linarith only [hl, hF]
  have hnear : (∑ ρ ∈ F, m ρ) ≤ ε / 2 := by
    apply le_trans _ hb.le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ρ hρ => mode_outside hj ρ
      (add_le_add_left (Finset.single_le_sum (f := fun z : NontrivialZero => |z.val.im|)
        (fun _ _ => abs_nonneg _) hρ) 1)
  calc
    _ ≤ ∫ t in (Icc (-U) U)ᶜ, ∑ ρ ∈ S, ‖mode j ρ t‖ := by
      exact integral_mono
        ((integrable_finsetSum S fun ρ _ => integrable_mode hj ρ).norm.integrableOn)
        ((integrable_finsetSum S fun ρ _ => (integrable_mode hj ρ).norm).integrableOn)
        (fun t => norm_sum_le _ _)
    _ = ∑ ρ ∈ S, m ρ :=
      integral_finsetSum S fun ρ _ => (integrable_mode hj ρ).norm.integrableOn
    _ ≤ ∑ ρ ∈ S ∪ F, m ρ := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun _ _ _ => integral_nonneg fun _ => norm_nonneg _)
    _ ≤ ε := by
      rw [← Finset.sum_sdiff hf]
      linarith only [hfar, hnear]

theorem mode_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧ ∀ S : Finset NontrivialZero, ∀ᶠ j in atTop,
      (∫ t in (Icc (-U) U)ᶜ, ‖∑ ρ ∈ S, mode j ρ t‖) ≤ ε := by
  obtain ⟨U, hu, h⟩ := mode_tail_uniform ε hε
  exact ⟨U, hu, fun S => h.mono fun _ hj => hj S⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.integral_norm_mode' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_norm_mode

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.mode_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mode_tail

end RiemannResearch.Analysis.QuadraticSelbergWindow
