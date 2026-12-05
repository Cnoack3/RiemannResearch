/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ZeroSumFilter

/-! # A fixed finite frequency band suffices at each tolerance

The remaining arithmetic input is `ZeroSumFilterBandUpper`. At every fixed
positive rational width and each fixed finite frequency radius at least one,
it bounds the filtered zero power from above by the full sine prediction
plus a vanishing error. The height threshold can depend on the radius.

The inverse-radius tail bound from `PositiveGapFourierTruncation` costs a
multiple of the actual width-one second moment. The estimate at width one
and a single sufficiently large fixed radius bounds this moment by absorption.
Consequently the tails are uniformly small for all widths. The reduction
uses no external short-window estimate or hypothesis on ties.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap PositiveGapFourierTruncation
open MarkedFourierTail TentFourierInversion
open GaussianSpectralWindows (windowFloor windowFloor_pos)

private def filterTail (B : ℝ) := {α : ℝ | B ≤ |α|}

def zeroSumFilterBandEnergy (T r B : ℝ) : ℝ :=
  (∫ α in (filterTail B)ᶜ, zeroSumFilter r α * projectedZeroPower T α) /
    (T * Real.log T / (2 * Real.pi))

def zeroFilterTailConstant : ℝ := 64 * (6 / windowFloor) / Real.pi^2

private theorem tailConstant_pos : 0 < zeroFilterTailConstant := by
  have hw := windowFloor_pos
  unfold zeroFilterTailConstant
  positivity

private theorem integrable_filterPower (T r : ℝ) :
    Integrable (fun α => zeroSumFilter r α * projectedZeroPower T α) := by
  simp only [zeroSumFilter, sub_mul, mul_assoc]
  exact ((zeroPower_integrable T r).const_mul 8).sub (zeroPower_integrable T (2*r))

/-- The contribution outside the band is nonnegative and bounded by a
multiple of the width-one moment divided by the band radius. -/
theorem zeroSumFilter_tail_bounds {T B : ℝ} (hT : 1 < T) (hB : 1 ≤ B) (r : ℝ) :
    0 ≤ zeroSumFilterEnergy T r - zeroSumFilterBandEnergy T r B ∧
      zeroSumFilterEnergy T r - zeroSumFilterBandEnergy T r B ≤
        zeroFilterTailConstant * unfoldedWindowEnergy T 1 / B := by
  let D := T * Real.log T / (2 * Real.pi)
  let F := fun α => zeroSumFilter r α * projectedZeroPower T α
  have hD : 0 < D := div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hw := windowFloor_pos
  have hi : Integrable F := integrable_filterPower T r
  have hm : MeasurableSet (filterTail B) := measurableSet_le measurable_const measurable_id.abs
  have hs : zeroSumFilterEnergy T r - zeroSumFilterBandEnergy T r B =
      (∫ α in filterTail B, F α) / D := by
    change (∫ α, F α) / D - (∫ α in (filterTail B)ᶜ, F α) / D = _
    rw [← integral_add_compl hm hi, add_div, add_sub_cancel_right]
  rw [hs]
  constructor
  · exact div_nonneg (integral_nonneg (fun α => mul_nonneg (zeroSumFilter_nonneg _ _) (sq_nonneg _))) hD.le
  have hsmall : (∫ α in filterTail B, F α) ≤
      8 * (∫ α in filterTail B, tentTransform r α * projectedZeroPower T α) := by
    rw [← integral_const_mul]
    apply integral_mono hi.integrableOn ((zeroPower_integrable T r).const_mul 8).integrableOn
    intro α
    dsimp only [F, zeroSumFilter]
    rw [sub_mul, mul_assoc]
    exact sub_le_self _ (mul_nonneg (tentTransform_nonneg _ _) (sq_nonneg _))
  have htail := triangle_frequency_tail Finset.univ (ordinateFrequency T) r hB
  have hcell := cellTriangle_le_physical hT (le_refl (1:ℝ))
  change cellTriangle Finset.univ (ordinateFrequency T) ≤ 2*D*unfoldedWindowEnergy T 1 at hcell
  have hb : (∫ α in filterTail B, tentTransform r α * projectedZeroPower T α) ≤
      4 * ((6 / windowFloor) * (2*D*unfoldedWindowEnergy T 1)) / (Real.pi^2 * B) := by
    apply htail.trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcell (by positivity)) (by norm_num))
      (by positivity)
  calc
    _ ≤ (8 * (4 * ((6 / windowFloor) * (2*D*unfoldedWindowEnergy T 1)) / (Real.pi^2 * B))) / D :=
      div_le_div_of_nonneg_right (hsmall.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) hD.le
    _ = _ := by
      unfold zeroFilterTailConstant
      field_simp [hD.ne', hBp.ne', hw.ne', Real.pi_ne_zero] <;> ring

/-- Sole open input, with T tending to infinity at each fixed finite B. -/
def ZeroSumFilterBandUpper : Prop :=
  ∀ q : ℚ, 0 < q → ∀ B : ℝ, 1 ≤ B → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, zeroSumFilterBandEnergy T q B ≤
      8 * sineWindowEnergy q - sineWindowEnergy (2 * (q : ℝ)) + ε

/-- One fixed band at width one controls the full unit-window moment. -/
theorem eventual_unit_width_bound_of_filterBandUpper (h : ZeroSumFilterBandUpper) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, unfoldedWindowEnergy T 1 ≤ C := by
  let B := 1 + zeroFilterTailConstant
  have hB : 1 ≤ B := le_add_of_nonneg_right tailConstant_pos.le
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let v := 8 * sineWindowEnergy 1 - sineWindowEnergy 2 + 1
  refine ⟨|v|, ?_⟩
  have hf := h 1 (by norm_num) B hB 1 zero_lt_one
  simp only [Rat.cast_one, mul_one] at hf
  filter_upwards [hf, eventually_gt_atTop (1 : ℝ)] with T hband hT
  change zeroSumFilterBandEnergy T 1 B ≤ v at hband
  let Y := unfoldedWindowEnergy T 1
  by_cases hY : 0 ≤ Y
  · have ht := (zeroSumFilter_tail_bounds hT hB 1).2
    have hfac : zeroFilterTailConstant * Y / B ≤ Y := by
      apply (div_le_iff₀ hBp).mpr
      dsimp only [B]
      nlinarith only [hY]
    have hu := ht.trans hfac
    rw [zeroSumFilterEnergy_eq hT zero_le_one] at hu
    dsimp only [Y] at hu hY
    linarith only [hu, unfoldedWindowEnergy_double_le hT zero_le_one, hband, le_abs_self v, hY]
  · exact (le_of_lt (lt_of_not_ge hY)).trans (abs_nonneg v)

theorem zeroSumFilterUpper_of_bandUpper (h : ZeroSumFilterBandUpper) : ZeroSumFilterUpper := by
  obtain ⟨C, hC⟩ := eventual_unit_width_bound_of_filterBandUpper h
  intro q hq ε he
  have hl : Tendsto (fun B : ℝ => zeroFilterTailConstant * C / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B, hB, hsmall⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (hl.eventually_lt_const (half_pos he))).exists
  filter_upwards [hC, h q hq B hB _ (half_pos he), eventually_gt_atTop (1 : ℝ)] with T hc hf ht
  have hb := ((zeroSumFilter_tail_bounds ht hB (q:ℝ)).2).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc tailConstant_pos.le) (zero_le_one.trans hB))
  linarith only [hf, hb, hsmall]

theorem zeroSumFilterBandUpper_iff_sineWindowMoment : ZeroSumFilterBandUpper ↔ SineWindowMoment := by
  rw [← zeroSumFilterUpper_iff_sineWindowMoment]
  refine ⟨zeroSumFilterUpper_of_bandUpper, ?_⟩
  intro h q hq B hB ε he
  filter_upwards [h q hq ε he, eventually_gt_atTop (1 : ℝ)] with T hf ht
  exact (sub_nonneg.mp (zeroSumFilter_tail_bounds ht hB (q:ℝ)).1).trans hf

theorem sampledPrimeTrace_of_zeroSumFilterBandUpper (h : ZeroSumFilterBandUpper)
    (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => sampledHorizontalArgument T q) atTop (𝓝 (sineGapMass q - q)) :=
  sampledPrimeTrace_of_zeroSumFilterUpper (zeroSumFilterUpper_of_bandUpper h) q hq

end RiemannResearch.Analysis.MontgomeryPrimeTrace
