/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualScaledHorizontalTightness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Sublogarithmic amplification of a tight horizontal mark

A field error bounded by `C n^(-a) exp(b Y)` tends to zero in probability
when `a > 0`, `b / log n → 0` and the occurrence-sampled marks `Y` are tight.
The cutoff is chosen for the probability tolerance before taking the height
limit. No exponential moment of the amplification is needed.
See the weak-comparison argument in `RH/SparsePrimePassageUniformIntegrability.md`.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Uniform deterministic envelope on a fixed bounded mark interval. -/
theorem fixed_mark_sublog_budget (n b : ℝ → ℝ) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun T => b T / Real.log (n T)) atTop (𝓝 0)) (M : ℝ) :
    Tendsto (fun T => C * (n T)^(-a) * Real.exp (b T * M)) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp hn
  have hbudget : Tendsto (fun T => C * (n T)^(-(a/2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < a/2)).comp hn).const_mul C
  have hm : Tendsto (fun T => (b T / Real.log (n T))*M) atTop (𝓝 0) := by
    simpa only [zero_mul] using hb.mul_const M
  apply squeeze_zero' _ _ hbudget
  · filter_upwards [hn.eventually_gt_atTop 1] with T h1
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
  · filter_upwards [hn.eventually_gt_atTop 1,hm.eventually_le_const (by linarith : 0 < a/2)]
      with T h1 hsmall
    have hL := Real.log_pos h1
    have hsmall' : b T * M ≤ (a/2) * Real.log (n T) := by
      apply (div_le_iff₀ hL).mp
      simpa only [div_mul_eq_mul_div] using hsmall
    rw [Real.rpow_def_of_pos (zero_lt_one.trans h1), Real.rpow_def_of_pos (zero_lt_one.trans h1),
      mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hsmall'])) hC

/-- The probability version uses the exact multiplicity-weighted finite sample.
The envelope may hold for all marks, including fixed exceptional zeros. -/
theorem sublog_error_vanishes_in_occurrences (n b : ℝ → ℝ) (error : ℝ → ℂ → ℝ)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun T => b T / Real.log (n T)) atTop (𝓝 0))
    (hb0 : ∀ᶠ T : ℝ in atTop, 0 ≤ b T) (ht : ScaledHorizontalTight)
    (hdom : ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, error T ρ ≤
      C * (n T)^(-a) * Real.exp (b T * (Real.log T * |ρ.re-1/2|))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T => (∑ c : Copies T, if δ < error T c.1.1 then (1:ℝ) else 0) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,_,hM⟩ := ht ε hε
  have hsmall := (fixed_mark_sublog_budget n b ha hC hn hb M).eventually_le_const hδ
  filter_upwards [hM,hsmall,hdom,hb0,eventually_gt_atTop (1:ℝ),hn.eventually_gt_atTop 0]
    with T hM hsmall hd hb0 hT hn0
  have hnn : 0 ≤ (∑ c : Copies T, if δ < error T c.1.1 then (1:ℝ) else 0) /
      (Ncount 0 T : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (Nat.cast_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnn]
  apply lt_of_le_of_lt _ hM
  rw [scaledHorizontalTail_eq_copies hT]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : M < Real.log T * |c.1.1.re - 1/2|
  · rw [if_pos hc]
    split_ifs <;> norm_num
  · have hgood : error T c.1.1 ≤ δ := (hd _).trans ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_gt hc) hb0))
        (mul_nonneg hC (Real.rpow_nonneg hn0.le _))).trans hsmall)
    simp only [if_neg hc, if_neg (not_lt.mpr hgood), le_refl]

end RiemannResearch.Analysis.ActualZeroOrdinate
