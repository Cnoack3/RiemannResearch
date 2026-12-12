/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotEffectiveCutoff
import RiemannResearch.Analysis.ActualMovingBlockGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Depth-dependent truncation of the moving detector

At k ≥ 2 shorten the scale T to T^(1-1/k). This incurs exactly exp 2 in
the natural moment error. On every fixed moving strip, the effective
polynomial then has fewer than T / (log T)^A terms for any fixed A,
uniformly over the strikes. This section needs no moment hypothesis.

Source: moving slope-two detector request and the repository's
Conrey–Baluyot effective cutoff estimates.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def movingScale (T : ℝ) (k : ℕ) : ℝ :=
  Real.exp (Real.log T - Real.log T / k)

def movingClip (T : ℝ) (k : ℕ) : ℕ :=
  ⌈10 * movingScale T k * Real.log T⌉₊

theorem movingScale_calibration {T : ℝ} (ht : 1 < T) {k : ℕ} (hk : 2 ≤ k) :
    T ^ (1 / 2 : ℝ) ≤ movingScale T k ∧
    1 / Real.log (movingScale T k) ≤ (k : ℝ) / Real.log T ∧
    movingScale T k ^ (-2 * ((k : ℝ) / Real.log T)) =
      Real.exp 2 * Real.exp (-2 * (k : ℝ)) := by
  have hl := Real.log_pos ht
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h₁ := (div_le_iff₀ hk0).mpr (show Real.log T ≤ Real.log T / 2 * k by
    linarith only [mul_le_mul_of_nonneg_left hkr hl.le])
  have h₂ : 0 < Real.log T - Real.log T / k := by linarith
  unfold movingScale
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (zero_lt_one.trans ht), Real.exp_le_exp]
    linarith only [h₁]
  · rw [Real.log_exp, div_le_div_iff₀ h₂ hl, mul_sub, mul_div_cancel₀ _ hk0.ne']
    linarith only [mul_le_mul_of_nonneg_right hkr hl.le]
  · rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    congr 1
    field_simp
    ring

/-- Any fixed logarithmic saving is available simultaneously for all
strikes in the moving strip. The bound includes the ceiling. -/
theorem eventually_movingClip_short {B : ℝ} (hB : 0 < B) (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      (movingClip T k : ℝ) * (Real.log T) ^ A ≤ T := by
  have hlim : Tendsto (fun T : ℝ => (Real.log (Real.log T)) ^ 2 *
      Real.exp (-Real.log (Real.log T))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  let R := 12 + |A|
  have hr : 0 < R := by unfold R; positivity
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    hlim.eventually_le_const (show 0 < 1 / (B * R) by positivity)] with T ht hj hq
  intro k hk hkB
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  change 1 ≤ Real.log (Real.log T) at hj
  have hj0 : 0 < Real.log (Real.log T) := by linarith only [hj]
  have hl1 : 1 ≤ Real.log T := by linarith only [hj, Real.log_le_sub_one_of_pos hl]
  rw [Real.exp_neg, Real.exp_log hl, ← div_eq_mul_inv, div_le_div_iff₀ hl (by positivity)] at hq
  have hbig : R * Real.log (Real.log T) ≤ Real.log T / k := by
    apply (le_div_iff₀ hk0).mpr
    apply (mul_le_mul_of_nonneg_left hkB (by positivity : 0 ≤ R * Real.log (Real.log T))).trans
    linarith only [hq]
  have hy := (Real.one_le_rpow ht.le (show (0 : ℝ) ≤ 1/2 by norm_num)).trans
    (movingScale_calibration ht hk).1
  have hy0 := zero_lt_one.trans_le hy
  have hceil : (movingClip T k : ℝ) ≤ 11 * movingScale T k * Real.log T := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 10 * movingScale T k * Real.log T by positivity)
    unfold movingClip
    linarith only [h, one_le_mul_of_one_le_of_one_le hy hl1]
  apply (mul_le_mul_of_nonneg_right hceil (Real.rpow_nonneg hl.le A)).trans
  rw [Real.rpow_def_of_pos hl, movingScale]
  have h11 : (11 : ℝ) ≤ Real.exp 11 := by linarith only [Real.add_one_le_exp 11]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le) hl.le) (Real.exp_pos _).le).trans
  have heq : Real.exp 11 * Real.exp (Real.log T - Real.log T / k) * Real.log T *
      Real.exp (Real.log (Real.log T) * A) =
      Real.exp (11 + (Real.log T - Real.log T / k) + Real.log (Real.log T) +
        Real.log (Real.log T) * A) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hl]
  rw [heq]
  apply le_trans _ (Real.exp_log ht0).le
  apply Real.exp_le_exp.mpr
  unfold R at hbig
  linarith only [hbig,hj,mul_le_mul_of_nonneg_left (le_abs_self A) hj0.le]

#print axioms eventually_movingClip_short

end RiemannResearch.Analysis.ConreyBaluyot
