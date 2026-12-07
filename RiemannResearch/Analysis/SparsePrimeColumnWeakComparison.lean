/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SparsePrimeCellPerturbation
import RiemannResearch.Analysis.HorizontalMarkSublogError

/-! # The simultaneous column bound and its sublogarithmic amplification

The exact prime rounding error is kept through the final comparison. The
product-space distance is the maximum of the three compact sup distances.
The coefficient multiplying the scaled mark is o(log n).
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualZeroOrdinate

def spikeGain (T : ℝ) := (4*spikeScale T+spikeRoundoff T)/Real.log T

theorem spikeGain_sublog :
    Tendsto (fun T => spikeGain T/Real.log (rows T:ℝ)) atTop (𝓝 0) := by
  let l (T : ℝ) := Real.log (rows T:ℝ)
  have hl : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp rows_real_tendsto
  have hs := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hl)).const_mul (4:ℝ)
  have he := (spikeRoundoff_tendsto.mul
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)).mul (tendsto_inv_atTop_zero.comp hl)
  have hsum := hs.add he
  simp only [mul_zero,zero_mul,add_zero] at hsum
  apply hsum.congr'
  filter_upwards [hl.eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually_gt_atTop 0] with T h₁ h₂
  change 4*(Real.sqrt (l T))⁻¹ + spikeRoundoff T*(Real.log T)⁻¹*(l T)⁻¹ =
    spikeGain T/l T
  have hs0 := (Real.sqrt_pos.mpr h₁).ne'
  change 4*(Real.sqrt (l T))⁻¹ + spikeRoundoff T*(Real.log T)⁻¹*(l T)⁻¹ =
    ((4*(Real.log T*Real.sqrt (l T))+spikeRoundoff T)/Real.log T)/l T
  have hratio : (Real.sqrt (l T))⁻¹ = Real.sqrt (l T)/l T := by
    field_simp [h₁.ne',hs0] <;> nlinarith only [Real.sq_sqrt h₁.le]
  rw [hratio]
  field_simp [h₂.ne',h₁.ne'] <;> ring

theorem spikeGain_eventually_nonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ spikeGain T := by
  filter_upwards [spikeScale_tendsto.eventually_ge_atTop 0,Real.tendsto_log_atTop.eventually_ge_atTop 0]
    with T hs hl
  exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) hs) (spikeRoundoff_nonneg T)) hl

/-- Three simultaneous compact-field errors with the unscaled mark. -/
theorem eventually_three_column_envelope (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder) :
    ∀ᶠ T : ℝ in atTop, ∀ ρ : ℂ, dist (modifiedThree K order T ρ) (three K order T ρ) ≤
      4*(rows T:ℝ)^(-(4/3):ℝ)*Real.exp ((4*spikeScale T+spikeRoundoff T)*|ρ.re-1/2|) := by
  filter_upwards [eventually_modifiedObservation_column_bound K order] with T h ρ
  exact max_le (h ρ .pareto) (max_le (h ρ .orbit) (h ρ .ingham))

/-- Direct application of the tightness/sublog argument to the sharp
simultaneous envelope in the four modified cells. -/
theorem column_envelope_vanishes_in_probability (K : Set (ℝ × ℝ)) [CompactSpace K]
    (order : RowOrder) (ht : ScaledHorizontalTight) {δ : ℝ} (hδ : 0<δ) :
    Tendsto (fun T => (∑ c : Copies T,
      if δ < dist (modifiedThree K order T c.1.1) (three K order T c.1.1) then (1:ℝ) else 0) /
      (Ncount 0 T:ℝ)) atTop (𝓝 0) := by
  apply sublog_error_vanishes_in_occurrences (fun T => (rows T:ℝ)) spikeGain
    (fun T ρ => dist (modifiedThree K order T ρ) (three K order T ρ))
    (a:=4/3) (C:=4) (by norm_num) (by norm_num) rows_real_tendsto spikeGain_sublog
    spikeGain_eventually_nonneg ht _ hδ
  filter_upwards [eventually_three_column_envelope K order,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with T h hL ρ
  have he : spikeGain T * (Real.log T * |ρ.re-1/2|) =
      (4*spikeScale T+spikeRoundoff T)*|ρ.re-1/2| := by
    unfold spikeGain
    field_simp [hL.ne']
  rw [he]
  exact h ρ

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
