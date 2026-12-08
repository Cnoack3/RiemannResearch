/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergDensityInterpolation

/-!
# Selberg density along moving abscissae

The tilted count is the ratio to a one-log bound with unit coefficient.
Baluyot's Theorem 1.2.1 supplies each fixed slope below 8/7 in the literature.
The corresponding Lean implication displays that premise. In the outer range
we instead use the proved curved Gabriel–Littlewood estimate and its exact
logarithmic surplus (Chourasiya and Simonič, https://arxiv.org/abs/2507.15184).
-/

noncomputable section
open Set Filter
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The real-part cut is inclusive and the count retains analytic order. -/
def selbergTiltRatio (T b σ : ℝ) : ℝ :=
  rightInclusiveCount T σ * Real.exp (b * ((σ - 1 / 2) * Real.log T)) / (T * Real.log T)

private theorem selbergTiltRatio_nonneg {T : ℝ} (hT : 1 < T) (b σ : ℝ) :
    0 ≤ selbergTiltRatio T b σ :=
  div_nonneg (mul_nonneg (rightInclusiveCount_nonneg _ _) (Real.exp_pos _).le)
    (mul_nonneg (by linarith) (Real.log_pos hT).le)

/-- A stronger fixed Selberg slope forces the tilted ratio to vanish on
every moving abscissa whose scaled displacement diverges. -/
theorem UniformSelbergDensity.tiltRatio_tendsto {a b : ℝ} (hs : UniformSelbergDensity a)
    (hba : b < a) {σ : ℝ → ℝ} (hσ : ∀ᶠ T in atTop, σ T ∈ Icc (1 / 2 : ℝ) 1)
    (hy : Tendsto (fun T => (σ T - 1 / 2) * Real.log T) atTop atTop) :
    Tendsto (fun T => selbergTiltRatio T b (σ T)) atTop (𝓝 0) := by
  obtain ⟨C, H, _, hH, hd⟩ := hs
  apply squeeze_zero' ((eventually_gt_atTop (1 : ℝ)).mono fun T hT =>
    selbergTiltRatio_nonneg hT _ _)
  · filter_upwards [eventually_ge_atTop H, hσ] with T hT hcut
    have ht := hH.trans_le hT
    have hb := (selbergDensityBound_iff_exp T C a (zero_lt_one.trans ht)).mp
      (hd T hT) (σ T) hcut
    dsimp only [selbergTiltRatio]
    apply (div_le_iff₀ (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht))).mpr
    calc
      _ ≤ (C * T * Real.log T * Real.exp (-(a * Real.log T) * (σ T - 1 / 2))) *
        Real.exp (b * ((σ T - 1 / 2) * Real.log T)) :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = C * Real.exp (-((a - b) * ((σ T - 1 / 2) * Real.log T))) * (T * Real.log T) := by
        rw [show -((a - b) * ((σ T - 1 / 2) * Real.log T)) =
          -(a * Real.log T) * (σ T - 1 / 2) + b * ((σ T - 1 / 2) * Real.log T) by ring,
          Real.exp_add]
        ring
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hy.const_mul_atTop (sub_pos.mpr hba))).const_mul C

/-- The source allows every fixed tilt below the limiting exponent, including
one quarter, simultaneously along any given moving cut. -/
theorem selbergTilt_tendsto_of_baluyot (hD : ConreyBaluyotDensityHypothesis)
    {b : ℝ} (hb : b < 8 / 7) {σ : ℝ → ℝ}
    (hσ : ∀ᶠ T in atTop, σ T ∈ Icc (1 / 2 : ℝ) 1)
    (hy : Tendsto (fun T => (σ T - 1 / 2) * Real.log T) atTop atTop) :
    Tendsto (fun T => selbergTiltRatio T b (σ T)) atTop (𝓝 0) := by
  let a := (max b 0 + 8 / 7) / 2
  have hm : max b 0 < (8 / 7 : ℝ) := max_lt hb (by norm_num)
  have ha : 0 < a := by dsimp [a]; linarith only [le_max_right b 0]
  have hba : b < a := by dsimp [a]; linarith only [le_max_left b 0, hm]
  exact (hD a ha (by dsimp [a]; linarith)).tiltRatio_tendsto hba hσ hy

/-- Exact logarithmic surplus for comparison with the native Ingham profile. -/
def selbergInghamSurplus (T b σ : ℝ) : ℝ :=
  let q := 3 * (1 - σ) / (2 - σ)
  (1 - q - b * (σ - 1 / 2)) * Real.log T - (1 + q) * Real.log (Real.log T)

/-- No external density input is needed where the exact Ingham surplus
diverges. The tilt may even depend on height in this statement. -/
theorem selbergTilt_tendsto_of_ingham_surplus {b σ : ℝ → ℝ}
    (hσ : ∀ᶠ T in atTop, σ T ∈ Icc (1 / 2 : ℝ) 1)
    (hgain : Tendsto (fun T => selbergInghamSurplus T (b T) (σ T)) atTop atTop) :
    Tendsto (fun T => selbergTiltRatio T (b T) (σ T)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := exists_ingham_littlewood_density_all_heights
  apply squeeze_zero' ((eventually_gt_atTop (1 : ℝ)).mono fun T hT =>
    selbergTiltRatio_nonneg hT _ _)
  · filter_upwards [eventually_ge_atTop (2 : ℝ), hσ] with T hT hcut
    have ht : 1 < T := by linarith
    have hp := zero_lt_one.trans ht
    have hL := Real.log_pos ht
    let q := 3 * (1 - σ T) / (2 - σ T)
    have hcount : rightInclusiveCount T (σ T) ≤ C * (T ^ q * (Real.log T) ^ (2 + q)) :=
      (hc T hT (σ T) hcut).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
    apply (div_le_iff₀ (mul_pos hp hL)).mpr
    calc
      _ ≤ C * (T ^ q * (Real.log T) ^ (2 + q)) * Real.exp (b T * ((σ T - 1 / 2) * Real.log T)) :=
        mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
      _ = C * Real.exp (-(selbergInghamSurplus T (b T) (σ T))) * (T * Real.log T) := by
        have hker : Real.exp (Real.log T * q) * Real.exp (Real.log (Real.log T) * (2 + q)) *
            Real.exp (b T * ((σ T - 1 / 2) * Real.log T)) =
            Real.exp (-selbergInghamSurplus T (b T) (σ T)) * (T * Real.log T) := by
          calc
            _ = Real.exp (Real.log T * q + Real.log (Real.log T) * (2 + q) +
                  b T * ((σ T - 1 / 2) * Real.log T)) := by rw [Real.exp_add, Real.exp_add]
            _ = Real.exp (-selbergInghamSurplus T (b T) (σ T) +
                  (Real.log T + Real.log (Real.log T))) := by
                congr 1
                dsimp [selbergInghamSurplus, q]
                ring
            _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hp, Real.exp_log hL]
        rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hL]
        linear_combination C * hker
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hgain).const_mul C

/-- At slope one quarter the native tangent's excess is already enough. -/
theorem quarterTilt_tendsto_of_loglog_surplus {σ : ℝ → ℝ}
    (hσ : ∀ᶠ T in atTop, σ T ∈ Icc (1 / 2 : ℝ) 1)
    (hy : Tendsto (fun T => (13 / 12 : ℝ) * ((σ T - 1 / 2) * Real.log T) -
      2 * Real.log (Real.log T)) atTop atTop) :
    Tendsto (fun T => selbergTiltRatio T (1 / 4) (σ T)) atTop (𝓝 0) := by
  apply selbergTilt_tendsto_of_ingham_surplus hσ
  refine tendsto_atTop_mono' atTop ?_ hy
  filter_upwards [eventually_ge_atTop (Real.exp 1), hσ] with T ht hcut
  have hp : 0 < T := (Real.exp_pos _).trans_le ht
  have hL : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) ht
  have hll := Real.log_nonneg hL
  let q := 3 * (1 - σ T) / (2 - σ T)
  have hq : q ≤ 1 - (4 / 3) * (σ T - 1 / 2) :=
    (ZeroDensityRate.ingham_exponent_le_affine_iff (4 / 3)).2 le_rfl (σ T) hcut
  have hq1 : q ≤ 1 := by linarith [hcut.1]
  change _ ≤ (1 - q - (1 / 4) * (σ T - 1 / 2)) * Real.log T - (1 + q) * Real.log (Real.log T)
  have first := mul_le_mul_of_nonneg_right hq (zero_le_one.trans hL)
  have second := mul_le_mul_of_nonneg_right hq1 hll
  nlinarith only [first, second]

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.UniformSelbergDensity.tiltRatio_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UniformSelbergDensity.tiltRatio_tendsto
/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selbergTilt_tendsto_of_baluyot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selbergTilt_tendsto_of_baluyot
/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selbergTilt_tendsto_of_ingham_surplus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selbergTilt_tendsto_of_ingham_surplus
/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.quarterTilt_tendsto_of_loglog_surplus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarterTilt_tendsto_of_loglog_surplus

end RiemannResearch.Analysis.ActualZeroOrdinate
