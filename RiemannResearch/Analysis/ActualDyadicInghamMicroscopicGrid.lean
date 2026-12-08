/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualDyadicInghamDetectorEquivalence
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A microscopic abscissa grid for the dyadic Ingham estimate

The [Formalization Atlas](https://riemann-formalization-atlas-20261116.dreamymeter1.chatgpt.site/current-proofs.html)
records the outstanding curved one-log estimate. For this estimate, rounding
the abscissa down by one grid cell changes the required majorant by at most
`exp 3`. The grid keeps the counted zero labels, including boundary ties.
-/

noncomputable section
open Set

namespace RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand

/-- The exact secant drop of the curved Ingham exponent. -/
theorem exponent_sub_exponent {σ τ : ℝ} (hσ : σ < 2) (hτ : τ < 2) :
    exponent σ - exponent τ = 3 * (τ - σ) / ((2 - σ) * (2 - τ)) := by
  unfold exponent
  field_simp [(sub_ne_zero.mpr hσ.ne.symm), (sub_ne_zero.mpr hτ.ne.symm)]
  ring

/-- One grid cell costs at most the fixed factor `exp 3` uniformly in height. -/
theorem rpow_exponent_le_of_grid_step {S σ τ : ℝ} (hS : 1 < S) (hστ : σ ≤ τ) (hτ : τ ≤ 1)
    (hstep : (τ - σ) * Real.log S ≤ 1) :
    S ^ exponent σ ≤ Real.exp 3 * S ^ exponent τ := by
  have hL : 0 < Real.log S := Real.log_pos hS
  have hσ' : σ < 2 := by linarith
  have hτ' : τ < 2 := by linarith
  have hd : 1 ≤ (2 - σ) * (2 - τ) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have he : exponent σ - exponent τ ≤ 3 * (τ - σ) := by
    rw [exponent_sub_exponent hσ' hτ']
    exact div_le_self (by linarith) hd
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hS), Real.rpow_def_of_pos (zero_lt_one.trans hS),
    ← Real.exp_add, Real.exp_le_exp]
  have hm := mul_le_mul_of_nonneg_left he hL.le
  linarith only [hm, hstep]

/-- The left grid point stays in the strip, with gap strictly less than one cell. -/
theorem exists_microscopic_grid_left {S σ : ℝ} (hS : 1 < S) (hσ : σ ∈ Ico (1 / 2 : ℝ) 1) :
    ∃ j : ℕ, (1 / 2 + (j : ℝ) / Real.log S) ∈ Ico (1 / 2 : ℝ) 1 ∧
      1 / 2 + (j : ℝ) / Real.log S ≤ σ ∧
      (σ - (1 / 2 + (j : ℝ) / Real.log S)) * Real.log S < 1 := by
  let L := Real.log S
  let x := (σ - 1 / 2) * L
  let j := ⌊x⌋₊
  have hL : 0 < L := Real.log_pos hS
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hσ.1) hL.le
  have hlo : (j : ℝ) ≤ x := Nat.floor_le hx
  have hhi : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
  have hb : 1 / 2 + (j : ℝ) / L ≤ σ := by
    have h := (div_le_iff₀ hL).mpr hlo
    linarith only [h]
  refine ⟨j, ⟨le_add_of_nonneg_right (by positivity), hb.trans_lt hσ.2⟩, hb, ?_⟩
  change (σ - (1 / 2 + (j : ℝ) / L)) * L < 1
  rw [show (σ - (1 / 2 + (j : ℝ) / L)) * L = x - j by
    dsimp [x]
    field_simp [hL.ne']
    ring]
  linarith only [hhi]

/-- The curved majorant tested at the left grid points at each height. -/
def MicroscopicGridBound : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ ∀ S : ℝ, H ≤ S → ∀ j : ℕ,
    let σ := 1 / 2 + (j : ℝ) / Real.log S
    σ < 1 → rightInclusiveWindow S (2 * S) σ ≤ C * S ^ exponent σ * Real.log S

private theorem window_antitone (H T : ℝ) {σ τ : ℝ} (hστ : σ ≤ τ) :
    rightInclusiveWindow H T τ ≤ rightInclusiveWindow H T σ := by
  classical
  unfold rightInclusiveWindow realSum
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  by_cases h : H < z.im ∧ τ ≤ z.re
  · simp [h, hστ.trans h.2]
  · simp only [if_neg h]
    split <;> positivity

/-- The one-log estimate is equivalent to the finite grid estimate at every large height. -/
theorem oneLog_iff_microscopicGridBound : DyadicInghamOneLog ↔ MicroscopicGridBound := by
  constructor
  · rintro ⟨C, H, hC, hH, hb⟩
    refine ⟨C, H, hC, hH, ?_⟩
    intro S hS j σ hσ
    have hL : 0 < Real.log S := Real.log_pos (hH.trans_le hS)
    have hlo : (1 / 2 : ℝ) ≤ σ := le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg j) hL.le)
    exact hb S hS σ ⟨hlo, hσ⟩
  · rintro ⟨C, H, hC, hH, hb⟩
    refine ⟨C * Real.exp 3, H, by positivity, hH, ?_⟩
    intro S hS σ hσ
    have hS' : 1 < S := hH.trans_le hS
    obtain ⟨j, hj, hle, hstep⟩ := exists_microscopic_grid_left hS' hσ
    let τ := 1 / 2 + (j : ℝ) / Real.log S
    have hp := rpow_exponent_le_of_grid_step hS' hle hσ.2.le hstep.le
    have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
      (Real.log_pos hS').le
    exact (window_antitone S (2 * S) hle).trans ((hb S hS j hj.2).trans (hc.trans_eq (by
      change C * (Real.exp 3 * S ^ exponent σ) * Real.log S = _
      unfold exponent
      ring)))

/-- The detector reduces to the microscopic grid and its actual occupied cap. -/
theorem detectorExcess_iff_microscopicGridBound_and_cap :
    DyadicInghamDetectorExcess ↔ MicroscopicGridBound ∧ OccupiedCap :=
  detectorExcess_iff_oneLog_and_cap.trans (and_congr oneLog_iff_microscopicGridBound Iff.rfl)

end RiemannResearch.Analysis.ActualZeroOrdinate.DyadicInghamBand
