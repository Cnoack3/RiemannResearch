/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotRayMellinSeparation
import RiemannResearch.Analysis.MellinGammaEnvelope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Joint absolute convergence on the Gaussian--Mellin rays

The Formalization Atlas's Gaussian shift obligation asks for domination as
the damping varies along the ray. Six Gamma recurrences on the line
`-1/2 + it` give a Cauchy majorant after the actual quartic Estermann bound.
In logarithmic ray coordinates the radius loss is absorbed by two shifted
Gaussian weights. This supplies Fubini for each of the signed rational twists.

Source for the contour setting: Baluyot, *On the Zeros of Riemann's
Zeta-function* (2017), §§3.1, 3.3. The bound below uses only the proved
positive-damping Laplace inequality and the existing Estermann growth.
-/

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology

namespace RiemannResearch.Analysis.ConreyBaluyot

private def halfLine (j : ℕ) (t : ℝ) : ℂ := (j : ℂ) - 1 / 2 + I * t

@[simp] private theorem halfLine_re (j : ℕ) (t : ℝ) :
    (halfLine j t).re = (j : ℝ) - 1 / 2 := by
  simp [halfLine, Complex.div_re]

@[simp] private theorem halfLine_im (j : ℕ) (t : ℝ) : (halfLine j t).im = t := by
  simp [halfLine, Complex.div_im]

private theorem halfLine_step (j : ℕ) (t : ℝ) : halfLine (j + 1) t = halfLine j t + 1 := by
  unfold halfLine
  push_cast
  ring

private theorem halfLine_norm_lower (j : ℕ) (t : ℝ) : 1 + |t| ≤ 3 * ‖halfLine j t‖ := by
  have hre : (1 / 2 : ℝ) ≤ |(halfLine j t).re| := by
    rw [halfLine_re]
    cases j with
    | zero => norm_num
    | succ j =>
        have hj : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
        rw [abs_of_nonneg (by linarith)]
        linarith
  have him := Complex.abs_im_le_norm (halfLine j t)
  rw [halfLine_im] at him
  linarith [Complex.abs_re_le_norm (halfLine j t)]

private theorem dampedGamma_halfLine_recur {lam : ℂ} (hlam : 0 < lam.re) (t : ℝ)
    (n j : ℕ) :
    ‖Gamma (halfLine j t) * lam ^ (-halfLine j t)‖ * (1 + |t|) ^ n ≤
      (3 * ‖lam‖) ^ n * ‖Gamma (halfLine (j + n) t) * lam ^ (-halfLine (j + n) t)‖ := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
      have hj : halfLine j t ≠ 0 := by
        intro h
        have hn := halfLine_norm_lower j t
        rw [h, norm_zero, mul_zero] at hn
        linarith [abs_nonneg t]
      have hlam0 : lam ≠ 0 := by
        intro he
        rw [he, Complex.zero_re] at hlam
        exact (lt_irrefl 0) hlam
      have he : ‖lam‖ * ‖Gamma (halfLine (j + 1) t) * lam ^ (-halfLine (j + 1) t)‖ =
          ‖halfLine j t‖ * ‖Gamma (halfLine j t) * lam ^ (-halfLine j t)‖ := by
        simpa only [norm_mul, ← halfLine_step] using
          congrArg norm (gamma_mul_cpow_neg_add_one_of_ne_zero hlam0 hj)
      have hs := mul_le_mul_of_nonneg_left (halfLine_norm_lower j t)
        (norm_nonneg (Gamma (halfLine j t) * lam ^ (-halfLine j t)))
      calc
        _ = (‖Gamma (halfLine j t) * lam ^ (-halfLine j t)‖ * (1 + |t|)) *
            (1 + |t|) ^ n := by rw [pow_succ]; ring
        _ ≤ (‖Gamma (halfLine j t) * lam ^ (-halfLine j t)‖ * (3 * ‖halfLine j t‖)) *
            (1 + |t|) ^ n := mul_le_mul_of_nonneg_right hs (by positivity)
        _ = (3 * ‖lam‖) * (‖Gamma (halfLine (j + 1) t) * lam ^ (-halfLine (j + 1) t)‖ *
            (1 + |t|) ^ n) := by
          rw [show ‖Gamma (halfLine j t) * lam ^ (-halfLine j t)‖ * (3 * ‖halfLine j t‖) =
            3 * (‖halfLine j t‖ * ‖Gamma (halfLine j t) * lam ^ (-halfLine j t)‖) by ring, ← he]
          ring
        _ ≤ (3 * ‖lam‖) * ((3 * ‖lam‖) ^ n *
            ‖Gamma (halfLine (j + 1 + n) t) * lam ^ (-halfLine (j + 1 + n) t)‖) :=
          mul_le_mul_of_nonneg_left (ih (j + 1)) (by positivity)
        _ = _ := by rw [show j + 1 + n = j + n.succ by omega, pow_succ]; ring

private theorem orthogonalRayDamping_re (a τ r : ℝ) :
    (orthogonalRayDamping a τ r).re = (2 * Real.pi * a) * r := by
  simp [orthogonalRayDamping, Complex.mul_re]

private theorem dampedGamma_logRay_bound {a τ : ℝ} (ha : 0 < a) (hτ : τ = 1 ∨ τ = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t : ℝ,
      let D := orthogonalRayDamping a τ (Real.exp x)
      ‖Gamma (halfLine 0 t) * D ^ (-halfLine 0 t)‖ * (1 + |t|) ^ 6 ≤
        C * ((1 + Real.exp x) ^ 6 * Real.exp (-(11 / 2) * x)) := by
  let d := 2 * Real.pi * a
  have hd : 0 < d := by dsimp [d]; positivity
  let C := (3 * d) ^ 6 * ((1 / d) ^ (11 / 2 : ℝ) * Real.Gamma (11 / 2))
  have hΓ : 0 ≤ Real.Gamma (11 / 2) := (Real.Gamma_pos_of_pos (by norm_num)).le
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x t D
  have hdRe : D.re = d * Real.exp x := orthogonalRayDamping_re a τ _
  have hp : 0 < D.re := hdRe ▸ mul_pos hd (Real.exp_pos x)
  have ht : ‖(τ : ℂ) * I‖ = 1 := by
    rcases hτ with rfl | rfl <;> simp [norm_mul]
  have hDn : ‖D‖ ≤ d * (1 + Real.exp x) := by
    change ‖(d : ℂ) * ((Real.exp x : ℂ) + (τ : ℂ) * I)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have hb := norm_add_le (Real.exp x : ℂ) ((τ : ℂ) * I)
    rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] at hb
    simpa only [add_comm] using hb
  have hscale : (1 / D.re) ^ (11 / 2 : ℝ) =
      (1 / d) ^ (11 / 2 : ℝ) * Real.exp (-(11 / 2) * x) := by
    rw [hdRe, show 1 / (d * Real.exp x) = (1 / d) * Real.exp (-x) by
      rw [Real.exp_neg]; ring, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have hG : ‖Gamma (halfLine 6 t) * D ^ (-halfLine 6 t)‖ ≤
      (1 / D.re) ^ (11 / 2 : ℝ) * Real.Gamma (11 / 2) := by
    have h6 : (halfLine 6 t).re = 11 / 2 := by rw [halfLine_re]; norm_num
    have h6p : 0 < (halfLine 6 t).re := by rw [h6]; norm_num
    have hb := gamma_mul_cpow_neg_norm_le h6p hp
    rw [h6] at hb
    exact hb
  calc
    _ ≤ (3 * ‖D‖) ^ 6 * ‖Gamma (halfLine 6 t) * D ^ (-halfLine 6 t)‖ :=
      dampedGamma_halfLine_recur hp t 6 0
    _ ≤ (3 * (d * (1 + Real.exp x))) ^ 6 *
        ((1 / D.re) ^ (11 / 2 : ℝ) * Real.Gamma (11 / 2)) := by gcongr
    _ = _ := by rw [hscale]; dsimp only [C]; ring

private theorem continuous_estermann_halfLine {K : ℕ} [NeZero K] (h : ZMod K)
    {α β : ℝ} (hα : α < 3 / 2) (hβ : β < 3 / 2) :
    Continuous (fun t : ℝ => estermann h (halfLine 0 t + (α : ℂ))
      (halfLine 0 t + (β : ℂ))) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hp (c : ℝ) (hc : c < 3 / 2) : halfLine 0 t + (c : ℂ) ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, halfLine_re, Nat.cast_zero, Complex.ofReal_re,
      Complex.one_re] at hr
    linarith
  exact (analyticAt_estermann_shifted h (α : ℂ) (β : ℂ) (hp α hα) (hp β hβ)).continuousAt.comp
    (show ContinuousAt (fun v => halfLine 0 v) t by unfold halfLine; fun_prop)

private theorem estermann_halfLine_growth {K : ℕ} [NeZero K] (h : ZMod K)
    {α β : ℝ} (hα : α ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) (hβ : β ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖estermann h (halfLine 0 t + (α : ℂ))
      (halfLine 0 t + (β : ℂ))‖ ≤ C * (1 + |t|) ^ 4 := by
  obtain ⟨C, T, hC, _, htail⟩ := exists_estermann_shifted_strip_bound (K := K)
    (α : ℂ) (β : ℂ) (a := -1 / 2) (b := -1 / 2)
    (by simpa using (show -1 < -1 / 2 + α by linarith [hα.1]))
    (by simpa using (show -1 < -1 / 2 + β by linarith [hβ.1]))
  let E := fun t : ℝ => estermann h (halfLine 0 t + (α : ℂ)) (halfLine 0 t + (β : ℂ))
  have he : Continuous E := continuous_estermann_halfLine h hα.2 hβ.2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn he.continuousOn
  refine ⟨max C B, hC.trans (le_max_left _ _), ?_⟩
  intro t
  change ‖E t‖ ≤ _
  by_cases ht : T ≤ |t|
  · have hb : ‖E t‖ ≤ C * |t| ^ 4 := by
      simpa [E, halfLine, div_eq_mul_inv, mul_comm] using htail h (-1 / 2) ⟨le_rfl, le_rfl⟩ t ht
    apply hb.trans
    gcongr
    · exact le_max_left _ _
    · linarith
  · have hp : 1 ≤ (1 + |t|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg t])
    exact (hB t (abs_le.mp (lt_of_not_ge ht).le)).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right (hC.trans (le_max_left _ _)) hp))

/-- The actual Mellin integrand on the negative line has a separated majorant.
The radius factor allows the damping to approach the imaginary axis. -/
theorem exists_estermannMellin_logRay_majorant {K : ℕ} [NeZero K] (h : ZMod K)
    {α β : ℝ} (hα : α ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) (hβ : β ∈ Ioo (-1 / 2 : ℝ) (3 / 2))
    {a τ : ℝ} (ha : 0 < a) (hτ : τ = 1 ∨ τ = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t : ℝ,
      ‖estermannMellinKernel h (α : ℂ) (β : ℂ) (orthogonalRayDamping a τ (Real.exp x))
        ((-(1 / 2 : ℝ) : ℂ) + I * t)‖ ≤
        C * (Real.exp (-(11 / 2) * x) + Real.exp (x / 2)) * (1 + t ^ 2)⁻¹ := by
  obtain ⟨A, hA, hgamma⟩ := dampedGamma_logRay_bound ha hτ
  obtain ⟨B, hB, hest⟩ := estermann_halfLine_growth h hα hβ
  refine ⟨64 * (A * B), by positivity, ?_⟩
  intro x t
  let r := Real.exp x
  let D := orthogonalRayDamping a τ r
  have hr : 0 ≤ r := (Real.exp_pos x).le
  have hp : (1 + r) ^ 6 ≤ 64 * (1 + r ^ 6) := by
    by_cases h : r ≤ 1
    · calc
        _ ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
        _ ≤ _ := by nlinarith [pow_nonneg hr 6]
    · have h₁ : 1 + r ≤ 2 * r := by linarith [le_of_not_ge h]
      calc
        _ ≤ (2 * r) ^ 6 := pow_le_pow_left₀ (by positivity) h₁ 6
        _ ≤ _ := by rw [mul_pow]; norm_num
  have hx : (1 + r ^ 6) * Real.exp (-(11 / 2) * x) =
      Real.exp (-(11 / 2) * x) + Real.exp (x / 2) := by
    rw [add_mul, one_mul]
    dsimp [r]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hv : ((-(1 / 2 : ℝ) : ℂ) + I * t) = halfLine 0 t := by
    simp [halfLine, Complex.ofReal_div]
  rw [hv, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)).mpr
  simp only [estermannMellinKernel, norm_mul]
  calc
    _ ≤ (‖Gamma (halfLine 0 t)‖ * ‖D ^ (-halfLine 0 t)‖ * (B * (1 + |t|) ^ 4)) *
        (1 + |t|) ^ 2 := by gcongr <;> exact hest t
    _ = B * (‖Gamma (halfLine 0 t) * D ^ (-halfLine 0 t)‖ * (1 + |t|) ^ 6) := by
      rw [norm_mul]; ring
    _ ≤ B * (A * ((1 + r) ^ 6 * Real.exp (-(11 / 2) * x))) :=
      mul_le_mul_of_nonneg_left (hgamma x t) hB
    _ ≤ B * (A * ((64 * (1 + r ^ 6)) * Real.exp (-(11 / 2) * x))) := by gcongr
    _ = _ := by rw [mul_assoc 64, hx]; ring

/-- Joint integrand, with the ray Jacobian included by using `r = exp x`. -/
def gaussianEstermannLogMellinKernel {K : ℕ} [NeZero K] (h : ZMod K)
    (α β l Δ u a τ x t : ℝ) : ℂ :=
  gaussianRayLogKernel l Δ u 0 ((x : ℂ) + (τ * (Real.pi / 2) : ℝ) * I) *
    estermannMellinKernel h (α : ℂ) (β : ℂ) (orthogonalRayDamping a τ (Real.exp x))
      ((-(1 / 2 : ℝ) : ℂ) + I * t)

private theorem norm_logGaussian_mul_exp (l Δ u φ x b : ℝ) :
    ‖gaussianRayLogKernel l Δ u 0 ((x : ℂ) + (φ : ℂ) * I)‖ * Real.exp (b * x) =
      ‖gaussianRayLogKernel (l - b) Δ u 0 ((x : ℂ) + (φ : ℂ) * I)‖ := by
  rw [norm_gaussianRayLogKernel, norm_gaussianRayLogKernel, ← Real.exp_add]
  congr 1
  ring

/-- Absolute convergence on the entire product is proved before exchanging the integrals. -/
theorem integrable_gaussianEstermannLogMellinKernel {K : ℕ} [NeZero K] (h : ZMod K)
    {α β : ℝ} (hα : α ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) (hβ : β ∈ Ioo (-1 / 2 : ℝ) (3 / 2))
    (l u : ℝ) {Δ a τ : ℝ} (hΔ : 0 < Δ) (ha : 0 < a) (hτ : τ = 1 ∨ τ = -1) :
    Integrable (fun p : ℝ × ℝ => gaussianEstermannLogMellinKernel h α β l Δ u a τ p.1 p.2)
      (volume.prod volume) := by
  let φ := τ * (Real.pi / 2)
  let G := fun l x : ℝ => gaussianRayLogKernel l Δ u 0 ((x : ℂ) + (φ : ℂ) * I)
  let D := fun x : ℝ => orthogonalRayDamping a τ (Real.exp x)
  let S := fun t : ℝ => (-(1 / 2 : ℝ) : ℂ) + I * t
  have hG : Continuous (G l) := by unfold G gaussianRayLogKernel; fun_prop
  have hD : Continuous D := by unfold D orthogonalRayDamping; fun_prop
  have hS : Continuous S := by unfold S; fun_prop
  have hΓ : Continuous (fun t => Gamma (S t)) := by
    simpa [S, div_eq_mul_inv, mul_comm] using
      continuous_Gamma_vertical_of_neg_one_lt (a := -1 / 2) (by norm_num) (by norm_num)
  have hE : Continuous (fun t => estermann h (S t + (α : ℂ)) (S t + (β : ℂ))) := by
    simpa [S, halfLine, Complex.ofReal_div] using continuous_estermann_halfLine h hα.2 hβ.2
  have hP : Continuous (fun p : ℝ × ℝ => D p.1 ^ (-S p.2)) := by
    apply (hD.comp continuous_fst).cpow (hS.comp continuous_snd).neg
    intro p
    apply Complex.mem_slitPlane_iff.mpr
    left
    change 0 < (orthogonalRayDamping a τ (Real.exp p.1)).re
    rw [orthogonalRayDamping_re]
    positivity
  have hc : Continuous (fun p : ℝ × ℝ =>
      gaussianEstermannLogMellinKernel h α β l Δ u a τ p.1 p.2) := by
    change Continuous (fun p : ℝ × ℝ => G l p.1 * ((Gamma (S p.2) * D p.1 ^ (-S p.2)) * _))
    exact (hG.comp continuous_fst).mul (((hΓ.comp continuous_snd).mul hP).mul
      (hE.comp continuous_snd))
  obtain ⟨C, hC, hbound⟩ := exists_estermannMellin_logRay_majorant h hα hβ ha hτ
  have hrad : Integrable (fun x : ℝ =>
      C * (‖G (l + 11 / 2) x‖ + ‖G (l - 1 / 2) x‖)) :=
    (((gaussianRayLogKernel_zero_integrable (l + 11 / 2) u φ hΔ).norm).add
      (gaussianRayLogKernel_zero_integrable (l - 1 / 2) u φ hΔ).norm).const_mul C
  refine (hrad.mul_prod integrable_inv_one_add_sq).mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  rw [gaussianEstermannLogMellinKernel, norm_mul]
  change ‖G l p.1‖ * ‖estermannMellinKernel h (α : ℂ) (β : ℂ) (D p.1) (S p.2)‖ ≤ _
  apply (mul_le_mul_of_nonneg_left (hbound p.1 p.2) (norm_nonneg _)).trans_eq
  have hneg : ‖G l p.1‖ * Real.exp (-(11 / 2) * p.1) = ‖G (l + 11 / 2) p.1‖ := by
    simpa only [G, sub_neg_eq_add] using norm_logGaussian_mul_exp l Δ u φ p.1 (-(11 / 2))
  have hpos : ‖G l p.1‖ * Real.exp (p.1 / 2) = ‖G (l - 1 / 2) p.1‖ := by
    rw [show p.1 / 2 = (1 / 2 : ℝ) * p.1 by ring]
    exact norm_logGaussian_mul_exp l Δ u φ p.1 (1 / 2)
  change _ = C * (‖G (l + 11 / 2) p.1‖ + ‖G (l - 1 / 2) p.1‖) * (1 + p.2 ^ 2)⁻¹
  rw [← hneg, ← hpos]
  ring

private theorem gaussian_mellinRemainder_after_exp {K : ℕ} [NeZero K] (h : ZMod K)
    (α β l Δ u a : ℝ) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (x : ℝ) :
    (Real.exp x : ℂ) * (gaussianRayIntegrand l Δ u 0 (τ * (Real.pi / 2)) (Real.exp x) *
      rayMellinRemainder h (α : ℂ) (β : ℂ) (-1 / 2) (orthogonalRayDamping a τ (Real.exp x))) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
        gaussianEstermannLogMellinKernel h α β l Δ u a τ x t := by
  let φ := τ * (Real.pi / 2)
  have hφ : -Real.pi < φ ∧ φ ≤ Real.pi := by
    rcases hτ with rfl | rfl <;> dsimp [φ] <;> constructor <;> linarith [Real.pi_pos]
  rw [← mul_assoc, gaussianRayIntegrand_exp l Δ u 0 x (τ * (Real.pi / 2)) hφ.1 hφ.2]
  unfold rayMellinRemainder gaussianEstermannLogMellinKernel
  rw [integral_const_mul]
  push_cast
  ring

/-- Exchange the right-angle ray and the negative vertical line while retaining
the original complex normalization. -/
theorem orthogonalRay_mellinRemainder_eq_swapped {K : ℕ} [NeZero K] (h : ZMod K)
    {α β : ℝ} (hα : α ∈ Ioo (-1 / 2 : ℝ) (3 / 2)) (hβ : β ∈ Ioo (-1 / 2 : ℝ) (3 / 2))
    (l u : ℝ) {Δ a τ : ℝ} (hΔ : 0 < Δ) (ha : 0 < a) (hτ : τ = 1 ∨ τ = -1) :
    (∫ r in Ioi 0, gaussianRayIntegrand l Δ u 0 (τ * (Real.pi / 2)) r *
      rayMellinRemainder h (α : ℂ) (β : ℂ) (-1 / 2) (orthogonalRayDamping a τ r)) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ∫ x : ℝ,
        gaussianEstermannLogMellinKernel h α β l Δ u a τ x t := by
  have hF := integrable_gaussianEstermannLogMellinKernel h hα hβ l u hΔ ha hτ
  rw [← integral_comp_exp_full]
  simp_rw [Complex.real_smul, gaussian_mellinRemainder_after_exp h α β l Δ u a hτ]
  rw [integral_const_mul, integral_integral_swap hF]

/-- The double-pole ray, including the principal-log residue and the swapped
negative-line term. The ray weight can have any real exponent `l`. -/
theorem orthogonalRay_collision_eq_swapped {K : ℕ} [NeZero K] (h : (ZMod K)ˣ)
    (l u : ℝ) {Δ a τ : ℝ} (hΔ : 0 < Δ) (ha : 0 < a) (hτ : τ = 1 ∨ τ = -1) :
    let G := gaussianRayIntegrand l Δ u 0 (τ * (Real.pi / 2))
    let D := orthogonalRayDamping a τ
    let R := fun r => G r * estermannMellinCollisionResidueSum (h : ZMod K) (D r)
    IntegrableOn R (Ioi 0) ∧
      (∫ r in Ioi 0, G r * estermannDampedSeries (h : ZMod K) 0 0
        (estermannRayArgument a τ (Real.pi / 2) r)) =
        (∫ r in Ioi 0, R r) + (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ∫ x : ℝ,
          gaussianEstermannLogMellinKernel (h : ZMod K) 0 0 l Δ u a τ x t := by
  dsimp only
  let G := gaussianRayIntegrand l Δ u 0 (τ * (Real.pi / 2))
  let D := orthogonalRayDamping a τ
  let R := fun r => G r * estermannMellinCollisionResidueSum (h : ZMod K) (D r)
  let F := fun r => G r * estermannDampedSeries (h : ZMod K) 0 0
    (estermannRayArgument a τ (Real.pi / 2) r)
  let V := fun r => G r * rayMellinRemainder (h : ZMod K) 0 0 (-1 / 2) (D r)
  have hφ : Real.pi / 2 ∈ Ioo 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  have hF : IntegrableOn F (Ioi 0) := integrableOn_gaussian_mul_orthogonal_estermann
    (h : ZMod K) 0 0 l u ha hΔ hτ
  have h0 : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := by norm_num
  have hP := integrable_gaussianEstermannLogMellinKernel (h : ZMod K) h0 h0 l u hΔ ha hτ
  have hV : IntegrableOn V (Ioi 0) := by
    rw [← integrable_comp_exp_full]
    have he (x : ℝ) : (Real.exp x : ℂ) * V (Real.exp x) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ,
          gaussianEstermannLogMellinKernel (h : ZMod K) 0 0 l Δ u a τ x t := by
      simpa only [V, G, D, Complex.ofReal_zero] using
        gaussian_mellinRemainder_after_exp (h : ZMod K) 0 0 l Δ u a hτ x
    simp_rw [Complex.real_smul, he]
    exact hP.integral_prod_left.const_mul _
  have hidentity (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : F r = R r + V r := by
    have hw : 0 < (estermannRayArgument a τ (Real.pi / 2) r).im := by
      rw [← Real.exp_log hr, estermannRayArgument_exp]
      exact estermannRayDisplacement_im_pos ha hφ hτ _
    have hs := estermannDampedSeries_diagonal_eq_residues_add_mellinIntegral h hw
      (a := -1 / 2) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    rw [orthogonalRayDamping_eq _ _ hτ] at hs
    simpa only [F, R, V, D, rayMellinRemainder, mul_add] using congrArg (G r * ·) hs
  have hR : IntegrableOn R (Ioi 0) := by
    apply (hF.sub hV).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change F r - V r = R r
    rw [hidentity r hr, add_sub_cancel_right]
  refine ⟨hR, ?_⟩
  change (∫ r in Ioi 0, F r) = (∫ r in Ioi 0, R r) + _
  calc
    _ = (∫ r in Ioi 0, R r) + ∫ r in Ioi 0, V r := by
      rw [← integral_add hR hV]
      exact setIntegral_congr_fun measurableSet_Ioi hidentity
    _ = _ := by
      congr 1
      simpa only [V, G, D, Complex.ofReal_zero] using
        orthogonalRay_mellinRemainder_eq_swapped (h : ZMod K) h0 h0 l u hΔ ha hτ

/-- One signed reduced twist, with the logarithmic ray evaluated inside the vertical integral. -/
def gaussianMellinRaySwapped {K : ℕ} [NeZero K] (H : ℕ) (l Δ u : ℝ) (τ : ℤ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ∫ x : ℝ,
    gaussianEstermannLogMellinKernel ((τ * (H : ℤ) : ℤ) : ZMod K) (2 * l - 1) 0
      l Δ u ((H : ℝ) / (K : ℝ)) (τ : ℝ) x t

/-- For each actual reduced twist the critical-line ray takes the double-pole residue. -/
theorem gaussianEstermannRay_critical_eq_collision_swapped {K H : ℕ} [NeZero K]
    (hH : 0 < H) (hcop : H.Coprime K) (u : ℝ) {Δ φ : ℝ}
    (hΔ : 0 < Δ) (hφ : φ ∈ Ioo 0 Real.pi) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) :
    let h : ZMod K := ((τ * (H : ℤ) : ℤ) : ZMod K)
    let G := gaussianRayIntegrand (1 / 2) Δ u 0 ((τ : ℝ) * (Real.pi / 2))
    let D := orthogonalRayDamping ((H : ℝ) / (K : ℝ)) (τ : ℝ)
    gaussianEstermannRay (K := K) H (1 / 2) Δ u φ τ =
      (∫ r in Ioi 0, G r * estermannMellinCollisionResidueSum h (D r)) +
        gaussianMellinRaySwapped (K := K) H (1 / 2) Δ u τ := by
  have hunit := (ZMod.isUnit_iff_coprime H K).2 hcop
  have hs : IsUnit ((τ * (H : ℤ) : ℤ) : ZMod K) := by
    rcases hτ with rfl | rfl
    · simpa using hunit
    · simpa using hunit.neg
  obtain ⟨v, hv⟩ := hs
  have hτ' : (τ : ℝ) = 1 ∨ (τ : ℝ) = -1 := by rcases hτ with rfl | rfl <;> norm_num
  have hratio : (0 : ℝ) < (H : ℝ) / (K : ℝ) := div_pos (by exact_mod_cast hH)
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K))
  have hright : Real.pi / 2 ∈ Ioo 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  rw [gaussianEstermannRay_angle_independent H (1 / 2) u hΔ hH hφ hright hτ]
  have he := (orthogonalRay_collision_eq_swapped v (1 / 2) u hΔ hratio hτ').2
  rw [hv] at he
  norm_num [gaussianEstermannRay, gaussianMellinRaySwapped, Complex.ofReal_div] at he ⊢
  exact he

theorem gaussianMellinRayParts_snd_eq_swapped {K H : ℕ} [NeZero K]
    (hH : 0 < H) (u : ℝ) {l Δ : ℝ} (hl : 1 / 2 < l) (hl' : l < 1) (hΔ : 0 < Δ)
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) :
    (gaussianMellinRayParts (K := K) H l Δ u τ).2 =
      gaussianMellinRaySwapped (K := K) H l Δ u τ := by
  have hratio : (0 : ℝ) < (H : ℝ) / (K : ℝ) := div_pos (by exact_mod_cast hH)
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K))
  have hτ' : (τ : ℝ) = 1 ∨ (τ : ℝ) = -1 := by rcases hτ with rfl | rfl <;> norm_num
  have hα : 2 * l - 1 ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
  have hβ : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (3 / 2) := by norm_num
  simpa only [gaussianMellinRayParts, gaussianMellinRaySwapped, Complex.ofReal_zero] using
    orthogonalRay_mellinRemainder_eq_swapped ((τ * (H : ℤ) : ℤ) : ZMod K)
      hα hβ l u hΔ hratio hτ'

/-- The two shifted vertical contributions for the actual reduced rational pair. -/
def reducedGaussianMellinSwapped (l Δ u : ℝ) (h k : ℕ) : ℂ :=
  if hp : 0 < h ∧ 0 < k then
    letI : NeZero (k / h.gcd k) := ⟨(Nat.div_gcd_pos_of_pos_right h hp.2).ne'⟩
    gaussianMellinRaySwapped (K := k / h.gcd k) (h / h.gcd k) l Δ u 1 +
      gaussianMellinRaySwapped (K := k / h.gcd k) (h / h.gcd k) l Δ u (-1)
  else 0

theorem reducedGaussianMellinParts_snd_eq_swapped (u : ℝ) {l Δ : ℝ}
    (hl : 1 / 2 < l) (hl' : l < 1) (hΔ : 0 < Δ) (h k : ℕ) :
    (reducedGaussianMellinParts l Δ u h k).2 = reducedGaussianMellinSwapped l Δ u h k := by
  by_cases hp : 0 < h ∧ 0 < k
  · obtain ⟨hh, hk, _⟩ := reducedRationalTwist_pos_coprime hp.1 hp.2
    letI : NeZero (k / h.gcd k) := ⟨hk.ne'⟩
    have hplus := gaussianMellinRayParts_snd_eq_swapped (K := k / h.gcd k) hh u hl hl' hΔ
      (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
    have hminus := gaussianMellinRayParts_snd_eq_swapped (K := k / h.gcd k) hh u hl hl' hΔ
      (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1)
    simp only [reducedGaussianMellinParts, reducedGaussianMellinSwapped, dif_pos hp,
      Prod.snd_add, hplus, hminus]
  · simp [reducedGaussianMellinParts, reducedGaussianMellinSwapped, hp]

/-- The actual finite mollifier moment with the exchanged integrals on both rays.
The full residue sum and the original signed pole term are retained. -/
theorem mollifiedGaussianMoment_eq_swapped_mellin (σ ε u : ℝ) {y l Δ : ℝ}
    (hy : 0 < y) (hl : 1 / 2 < l) (hl' : l < 1) (hΔ : 0 < Δ) :
    (mollifiedGaussianMoment σ y ε l Δ u : ℂ) =
      mollifiedGaussianTwistSum σ y ε l (fun h k => (reducedGaussianMellinParts l Δ u h k).1) +
      mollifiedGaussianTwistSum σ y ε l (reducedGaussianMellinSwapped l Δ u) -
      ((2 * Real.sqrt Real.pi / Δ : ℝ) : ℂ) * mollifiedGaussianPoleCoeff σ y ε l Δ u := by
  simpa only [reducedGaussianMellinParts_snd_eq_swapped u hl hl' hΔ] using
    mollifiedGaussianMoment_eq_mellinParts σ ε u hy hl hl' hΔ


/-- The double-pole residue on one signed reduced ray. -/
def gaussianCollisionRayResidue {K : ℕ} [NeZero K] (H : ℕ) (Δ u : ℝ) (τ : ℤ) : ℂ :=
  ∫ r in Ioi 0, gaussianRayIntegrand (1 / 2) Δ u 0 ((τ : ℝ) * (Real.pi / 2)) r *
    estermannMellinCollisionResidueSum ((τ * (H : ℤ) : ℤ) : ZMod K)
      (orthogonalRayDamping ((H : ℝ) / (K : ℝ)) (τ : ℝ) r)

/-- The two double-pole residues for the actual reduced rational pair. -/
def reducedGaussianCollisionResidue (Δ u : ℝ) (h k : ℕ) : ℂ :=
  if hp : 0 < h ∧ 0 < k then
    letI : NeZero (k / h.gcd k) := ⟨(Nat.div_gcd_pos_of_pos_right h hp.2).ne'⟩
    gaussianCollisionRayResidue (K := k / h.gcd k) (h / h.gcd k) Δ u 1 +
      gaussianCollisionRayResidue (K := k / h.gcd k) (h / h.gcd k) Δ u (-1)
  else 0

theorem reducedGaussianEstermannPair_critical_eq_swapped (u : ℝ) {Δ φ : ℝ}
    (hΔ : 0 < Δ) (hφ : φ ∈ Ioo 0 Real.pi) (h k : ℕ) :
    reducedGaussianEstermannPair (1 / 2) Δ u φ h k =
      reducedGaussianCollisionResidue Δ u h k + reducedGaussianMellinSwapped (1 / 2) Δ u h k := by
  by_cases hp : 0 < h ∧ 0 < k
  · obtain ⟨hh, hk, hcop⟩ := reducedRationalTwist_pos_coprime hp.1 hp.2
    letI : NeZero (k / h.gcd k) := ⟨hk.ne'⟩
    have hplus := gaussianEstermannRay_critical_eq_collision_swapped (K := k / h.gcd k)
      hh hcop u hΔ hφ (Or.inl rfl : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1)
    have hminus := gaussianEstermannRay_critical_eq_collision_swapped (K := k / h.gcd k)
      hh hcop u hΔ hφ (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1)
    simp only [reducedGaussianEstermannPair, reducedGaussianCollisionResidue,
      reducedGaussianMellinSwapped, dif_pos hp, gaussianCollisionRayResidue, hplus, hminus]
    abel
  · simp [reducedGaussianEstermannPair, reducedGaussianCollisionResidue,
      reducedGaussianMellinSwapped, hp]

/-- The actual critical-line moment with both double-pole residues, the
exchanged Mellin integrals and the original signed pole term. -/
theorem mollifiedGaussianMoment_critical_eq_collision_swapped (σ ε u : ℝ) {y Δ : ℝ}
    (hy : 0 < y) (hΔ : 0 < Δ) :
    (mollifiedGaussianMoment σ y ε (1 / 2) Δ u : ℂ) =
      mollifiedGaussianTwistSum σ y ε (1 / 2) (reducedGaussianCollisionResidue Δ u) +
      mollifiedGaussianTwistSum σ y ε (1 / 2) (reducedGaussianMellinSwapped (1 / 2) Δ u) -
      ((2 * Real.sqrt Real.pi / Δ : ℝ) : ℂ) *
        mollifiedGaussianPoleCoeff σ y ε (1 / 2) Δ u := by
  have hφ : Real.pi / 2 ∈ Ioo 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  rw [mollifiedGaussianMoment_eq_estermann (l := 1 / 2) σ ε u hy
    (by norm_num) (by norm_num) hΔ hφ]
  unfold mollifiedGaussianEstermannValue mollifiedGaussianTwistSum
  simp_rw [reducedGaussianEstermannPair_critical_eq_swapped u hΔ hφ, mul_add,
    Finset.sum_add_distrib]

end RiemannResearch.Analysis.ConreyBaluyot
