/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualZeroTailReflection
import RiemannResearch.Analysis.CoshTaylorRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflection and frequency comparison for inclusive far-strip moments

Reflection preserves the height and analytic order of every zero. With the
threshold strictly above one half, it pairs the two inclusive strips exactly,
including zeros at the thresholds. The test may contain an edge cutoff or a
signed weight. For a nonnegative cutoff we also bound the individual tilted
polynomial moments and the horizontal Taylor remainders used in Landau and FMZ.
-/

noncomputable section
open Set Zeta23

namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

/-- Sum over the positive-height right strip, with analytic multiplicities. -/
def rightEdgeSum (T b : ℝ) (f : ℝ → ℝ) : ℝ :=
  realSum T (fun ρ => if b ≤ ρ.re then f ρ.re else 0)

/-- Evaluate the test at the right abscissa associated to the absolute
horizontal displacement of each positive-height zero. -/
def absoluteEdgeSum (T b : ℝ) (f : ℝ → ℝ) : ℝ :=
  realSum T (fun ρ => if b ≤ 1 / 2 + |ρ.re - 1 / 2| then
    f (1 / 2 + |ρ.re - 1 / 2|) else 0)

/-- Equal analytic multiplicities on the two reflected strips, for every test. -/
theorem absoluteEdgeSum_eq_twice_rightEdgeSum (T b : ℝ) (hb : 1 / 2 < b) (f : ℝ → ℝ) :
    absoluteEdgeSum T b f = 2 * rightEdgeSum T b f := by
  let g : ℂ → ℝ := fun ρ => if b ≤ ρ.re then f ρ.re else 0
  have h : (fun ρ : ℂ => if b ≤ 1 / 2 + |ρ.re - 1 / 2| then
        f (1 / 2 + |ρ.re - 1 / 2|) else 0) = fun ρ => g ρ + g (reflect ρ) := by
    funext ρ
    dsimp only [g]
    rw [reflect_re]
    by_cases hρ : 0 ≤ ρ.re - 1 / 2
    · have he : 1 / 2 + (ρ.re - 1 / 2) = ρ.re := by ring
      have hn : ¬ b ≤ 1 - ρ.re := by linarith
      simp only [abs_of_nonneg hρ, he, if_neg hn, add_zero]
    · have he : 1 / 2 + -(ρ.re - 1 / 2) = 1 - ρ.re := by ring
      have hn : ¬ b ≤ ρ.re := by linarith
      simp only [abs_of_nonpos (le_of_not_ge hρ), he, if_neg hn, zero_add]
  unfold absoluteEdgeSum
  rw [h, realSum_add, realSum_reflect T g]
  change rightEdgeSum T b f + rightEdgeSum T b f = 2 * rightEdgeSum T b f
  ring

/-- Compare two weighted tests on the abscissas actually occurring in the strip. -/
theorem absoluteEdgeSum_le_scaled (T b : ℝ) (f g : ℝ → ℝ) (K : ℝ)
    (h : ∀ x ∈ Ico b 1, f x ≤ g x * K) :
    absoluteEdgeSum T b f ≤ absoluteEdgeSum T b g * K := by
  unfold absoluteEdgeSum
  rw [← realSum_mul_const]
  apply realSum_mono
  intro ρ hρ
  by_cases hx : b ≤ 1 / 2 + |ρ.re - 1 / 2|
  · simp only [if_pos hx]
    exact h _ ⟨hx, by linarith only [displacement_lt_half hρ]⟩
  · simp only [if_neg hx, zero_mul, le_refl]

private theorem exp_displacement_frequency_le {x b v V : ℝ} (hbx : b ≤ x) (hvV : v ≤ V) :
    Real.exp (v * (x - 1 / 2)) ≤
      Real.exp (V * (x - 1 / 2)) * Real.exp (-(V - v) * (b - 1 / 2)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hvV) (sub_nonneg.mpr hbx)]

/-- Each localized far-strip polynomial moment inherits the exponential
estimate and the extra decay for a frequency below the chosen tilt. -/
theorem absoluteEdgeSum_pow_exp_le (T b v V : ℝ) (k : ℕ) (mask : ℝ → ℝ)
    (hb : 1 / 2 ≤ b) (hvV : v ≤ V) (hm : ∀ x, 0 ≤ mask x) :
    absoluteEdgeSum T b (fun x => mask x * (x - 1 / 2) ^ k * Real.exp (v * (x - 1 / 2))) ≤
      absoluteEdgeSum T b (fun x => mask x * Real.exp (V * (x - 1 / 2))) *
        ((1 / 2 : ℝ) ^ k * Real.exp (-(V - v) * (b - 1 / 2))) := by
  apply absoluteEdgeSum_le_scaled
  intro x hx
  have hpow : (x - 1 / 2) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (sub_nonneg.mpr (hb.trans hx.1)) (by linarith only [hx.2]) k
  have hh := mul_le_mul hpow (exp_displacement_frequency_le hx.1 hvV)
    (Real.exp_pos _).le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)
  calc
    _ = mask x * ((x - 1 / 2) ^ k * Real.exp (v * (x - 1 / 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (hm x)
    _ = _ := by ring

/-- The localized far contribution to every horizontal cosh Taylor remainder.
The intermediate positive frequency `v` gives a factor vanishing to order
`2*(J+1)` at zero. The difference `V-v` gives the far-strip exponential gain. -/
theorem absoluteEdgeSum_coshTaylorRemainder_le (T b u v V : ℝ) (J : ℕ) (mask : ℝ → ℝ)
    (hb : 1 / 2 ≤ b) (hv : 0 < v) (hu : |u| ≤ v) (hvV : v ≤ V) (hm : ∀ x, 0 ≤ mask x) :
    absoluteEdgeSum T b (fun x => mask x * Real.coshTaylorRemainder J (u * (x - 1 / 2))) ≤
      absoluteEdgeSum T b (fun x => mask x * Real.exp (V * (x - 1 / 2))) *
        ((|u| / v) ^ (2 * (J + 1)) * Real.exp (-(V - v) * (b - 1 / 2))) := by
  apply absoluteEdgeSum_le_scaled
  intro x hx
  have hd := sub_nonneg.mpr (hb.trans hx.1)
  have hcosh : Real.cosh (v * (x - 1 / 2)) - 1 ≤ Real.exp (v * (x - 1 / 2)) := by
    rw [Real.cosh_eq]
    have hneg := Real.exp_le_exp.mpr (neg_le_self (mul_nonneg hv.le hd))
    linarith only [hneg]
  have hq := pow_nonneg (div_nonneg (abs_nonneg u) hv.le) (2 * (J + 1))
  have h₁ := Real.coshTaylorRemainder_frequency_le J u v (x - 1 / 2) hv hu hd
  have h₂ := mul_le_mul_of_nonneg_left (hcosh.trans (exp_displacement_frequency_le hx.1 hvV)) hq
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (hm x)
    _ = _ := by ring

end RiemannResearch.Analysis.ActualZeroOrdinate
