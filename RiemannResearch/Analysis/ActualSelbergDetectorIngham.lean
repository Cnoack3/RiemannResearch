/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualDyadicInghamOneLogBand
import RiemannResearch.Analysis.ActualDyadicInghamDetector
import RiemannResearch.Analysis.ActualInghamDensityBound
import RiemannResearch.Analysis.ActualSelbergDyadicAssembly
import RiemannResearch.Analysis.ActualSelbergIngham
import RiemannResearch.Analysis.ActualSelbergTransitionWindow
import RiemannResearch.Analysis.ActualSelbergTruncatedNearLine
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroDensityLogExcess
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A compact slope-two detector and the one-log Ingham curve

Source: user-provided detector proposal, December 11. The one-log Ingham
input is the P184 formulation documented in ActualSelbergTransitionWindow.
The comparisons below use only the stated inputs and actual zero counts.

For 4/3 < a < 2 the Ingham power reaches the target at c = 2 - 2/a.
Monotonicity lets the detector stop earlier, at b = (3a-2)/4. A strict
extension past b removes the need for a one-log Ingham hypothesis.
Neither argument sums slope two uniformly up to the edge of the strip.
-/

noncomputable section
open Set Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Open analytic input. The truncated excess estimate includes the cap
error and only starts beyond a fixed logarithmic displacement. -/
def SlopeTwoDetectorExcess (b : ℝ) : Prop :=
  ∃ A D E H : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ 1 < H ∧
    ∀ T : ℝ, H ≤ T → ∀ v ∈ Icc (1 / 2 + A / Real.log T) b,
      rightLogExcessWindow (T / 2) T v ≤
        D * T * Real.exp (-(2 * Real.log T) * (v - 1 / 2)) + E * Real.log T

/-- Compact slope-two count, also usable with a physical detector provider. -/
def SlopeTwoDyadicWindows (b : ℝ) : Prop :=
  ∃ D H : ℝ, 0 ≤ D ∧ 1 < H ∧ ∀ T : ℝ, 2 * H ≤ T → ∀ σ ∈ Icc (1 / 2 : ℝ) b,
    rightInclusiveWindow (T / 2) T σ ≤ D * T ^ (2 * (1 - σ)) * Real.log T

theorem SlopeTwoDetectorExcess.windows {b : ℝ} (h : SlopeTwoDetectorExcess b)
    (hb : b < 1) : SlopeTwoDyadicWindows b := by
  obtain ⟨A, D, E, H, hD, hE, hH, hd⟩ := h
  have he : 1 / 2 + (b - 1 / 2) = b := by ring
  obtain ⟨K, L, hK, hL, hw⟩ := dyadic_window_bound_of_truncated_near_excess
    (a := 2) (η := b - 1 / 2) (A := A) (by norm_num) (by linarith)
    ⟨D, E, H, hD, hE, hH, by rwa [he]⟩
  rw [he] at hw
  refine ⟨K, L, hK, hL, ?_⟩
  intro T hT σ hσ
  rw [show 2 * (1 - σ) = 1 - 2 * (σ - 1 / 2) by ring]
  exact hw T (by linarith) σ hσ

/-- Monotonicity keeps the boundary atom in each inclusive window. -/
theorem rightInclusiveWindow_antitone (H T : ℝ) :
    Antitone (rightInclusiveWindow H T) := by
  intro α β hab
  unfold rightInclusiveWindow
  apply realSum_mono
  intro ρ _
  by_cases hβ : H < ρ.im ∧ β ≤ ρ.re
  · simp [hβ.1, hβ.2, hab.trans hβ.2]
  · simp only [if_neg hβ]
    split_ifs <;> norm_num

/-- The exact excess in the detector exponent at the Ingham switch. -/
theorem slopeTwo_detector_margin {a : ℝ} (ha : 0 < a) (b : ℝ) :
    1 - a * ((2 - 2 / a) - 1 / 2) - 2 * (1 - b) =
      2 * (b - (3 * a - 2) / 4) := by
  field_simp
  ring

/-- A detector through b suffices for a target through c as soon as the
frozen boundary budget at b pays the target price at c. -/
theorem SlopeTwoDyadicWindows.assemble {a b c : ℝ} (hw : SlopeTwoDyadicWindows b)
    (ha : 0 < a) (ha2 : a < 2) (hb : 1 / 2 ≤ b)
    (hcover : a * (c - 1 / 2) ≤ 2 * (b - 1 / 2))
    (hfar : ∃ F L : ℝ, 0 ≤ F ∧ 1 < L ∧ ∀ T : ℝ, 2 * L ≤ T → ∀ σ ∈ Icc c 1,
      rightInclusiveWindow (T / 2) T σ ≤ F * T ^ (1 - a * (σ - 1 / 2)) * Real.log T) :
    UniformSelbergDensity a := by
  obtain ⟨D, H, hD, hH, hd⟩ := hw
  obtain ⟨F, L, _, _, hf⟩ := hfar
  apply uniformSelbergDensity_of_dyadic_windows ha.le ha2
  refine ⟨max D F, max H L, hD.trans (le_max_left _ _), hH.trans_le (le_max_left _ _), ?_⟩
  intro T hT σ hσ
  have hHT : 2 * H ≤ T := by linarith only [hT, le_max_left H L]
  have hT1 : 1 ≤ T := by linarith only [hHT, hH]
  have hlog := Real.log_nonneg hT1
  have hp := Real.rpow_nonneg (zero_le_one.trans hT1) (1 - a * (σ - 1 / 2))
  by_cases hs : c ≤ σ
  · exact (hf T (by linarith only [hT, le_max_right H L]) σ ⟨hs, hσ.2⟩).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right D F) hp) hlog)
  have hpow : 2 * (1 - min σ b) ≤ 1 - a * (σ - 1 / 2) := by
    rcases le_total σ b with h | h
    · rw [min_eq_left h]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha2.le) (sub_nonneg.mpr hσ.1)]
    · rw [min_eq_right h]
      linarith only [hcover, mul_le_mul_of_nonneg_left (le_of_not_ge hs) ha.le]
  apply ((rightInclusiveWindow_antitone (T / 2) T (min_le_left σ b)).trans
    (hd T hHT _ ⟨le_min hσ.1 hb, min_le_right _ _⟩)).trans
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hT1 hpow) hD).trans
      (mul_le_mul_of_nonneg_right (le_max_left D F) hp)) hlog

/-- At equality only the Ingham estimate to the right of the crossover
is used. The threshold one is empty. -/
theorem SlopeTwoDyadicWindows.of_ingham_oneLog {a b : ℝ} (hw : SlopeTwoDyadicWindows b)
    (ha : 4 / 3 < a) (ha2 : a < 2) (hb : (3 * a - 2) / 4 ≤ b)
    (hi : DyadicInghamOneLog) : UniformSelbergDensity a := by
  have hp : 0 < a := by linarith
  have hl : 1 / 2 < 2 - 2 / a := by
    have := (div_lt_iff₀ hp).mpr (show 2 < (3 / 2) * a by linarith)
    linarith
  apply hw.assemble (c := 2 - 2 / a) hp ha2 (by linarith)
    (by linarith only [slopeTwo_detector_margin hp b, hb])
  obtain ⟨C, H, hC, hH, hI⟩ := hi
  refine ⟨C, H, hC, hH, ?_⟩
  intro T hT σ hσ
  have hS : H ≤ T / 2 := by linarith
  have hS1 : 1 ≤ T / 2 := hH.le.trans hS
  have hST : T / 2 ≤ T := by linarith
  have hT1 := hS1.trans hST
  rcases hσ.2.eq_or_lt with he | he
  · subst σ
    rw [DyadicInghamBand.count_at_one]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hT1) _))
      (Real.log_nonneg hT1)
  have hd : 0 < 2 - σ := by linarith
  have hq := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
    (sub_nonneg.mpr hσ.2)) hd.le
  have heq : a * (2 - 2 / a) = 2 * a - 2 := by field_simp
  have hrate : a ≤ 2 / (2 - σ) := (le_div_iff₀ hd).mpr (by
    linarith only [heq, mul_le_mul_of_nonneg_left hσ.1 hp.le])
  have hpower : 3 * (1 - σ) / (2 - σ) ≤ 1 - a * (σ - 1 / 2) := by
    rw [show 3 * (1 - σ) / (2 - σ) = 1 - 2 / (2 - σ) * (σ - 1 / 2) by
      field_simp
      ring]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hrate (sub_nonneg.mpr
      (hl.le.trans hσ.1))) 1
  have hw' := hI (T / 2) hS σ ⟨hl.le.trans hσ.1, he⟩
  rw [show 2 * (T / 2) = T by ring] at hw'
  have hpow := (Real.rpow_le_rpow (zero_le_one.trans hS1) hST hq).trans
    (Real.rpow_le_rpow_of_exponent_le hT1 hpower)
  exact hw'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC)
    (Real.log_le_log (zero_lt_one.trans_le hS1) hST) (Real.log_nonneg hS1)
    (mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans hT1) _)))

/-- The two distinct analytic detector estimates are hypotheses. -/
theorem uniformSelbergDensity_of_two_detectors {a : ℝ}
    (ha : 4 / 3 < a) (ha2 : a < 2)
    (hd : SlopeTwoDetectorExcess ((3 * a - 2) / 4))
    (hi : DyadicInghamDetectorExcess) : UniformSelbergDensity a :=
  (hd.windows (by linarith)).of_ingham_oneLog ha ha2 le_rfl
    (dyadicInghamOneLog_of_detectorExcess hi)

/-- The detector ends at 7/10, before the Ingham switch at 3/4.
The minimum full-strip power is 1/5. -/
theorem uniformSelbergDensity_eight_fifths_of_oneLog
    (hd : SlopeTwoDetectorExcess (7 / 10)) (hi : DyadicInghamOneLog) :
    UniformSelbergDensity (8 / 5) :=
  (hd.windows (by norm_num)).of_ingham_oneLog (by norm_num) (by norm_num)
    (by norm_num) hi

/-- Strict overlap buys back four logarithms using the repository's proved
Ingham bound. Only the compact slope-two windows remain as input. -/
theorem SlopeTwoDyadicWindows.of_strict_overlap {a b : ℝ} (hw : SlopeTwoDyadicWindows b)
    (ha : 4 / 3 < a) (ha2 : a < 2) (hb : (3 * a - 2) / 4 < b) :
    UniformSelbergDensity a := by
  have hp : 0 < a := by linarith
  let η := min (1 / 2 : ℝ) ((2 * b - 1) / a)
  have he : 0 < η := lt_min (by norm_num) (div_pos (by linarith) hp)
  have he' : η ≤ 1 / 2 := min_le_left _ _
  have hc := (le_div_iff₀ hp).mp (show η ≤ (2 * b - 1) / a from min_le_right _ _)
  have hgap : a < 4 / (3 - 2 * η) := by
    apply (lt_div_iff₀ (by linarith : 0 < 3 - 2 * η)).mpr
    rcases min_choice (1 / 2 : ℝ) ((2 * b - 1) / a) with h | h
    · change η = _ at h
      rw [h]
      linarith
    · change η = _ at h
      have heq : η * a = 2 * b - 1 := by rw [h, div_mul_cancel₀ _ hp.ne']
      linarith only [heq, hb]
  apply hw.assemble (c := 1 / 2 + η) hp ha2 (by linarith) (by linarith only [hc])
  obtain ⟨F, L, hF, hL, hf⟩ :=
    exists_selberg_far_windows_of_ingham_sharp hgap he he' inghamDensityBound
  exact ⟨F, L, hF, hL, fun T hT => hf T (by linarith)⟩

/-- The slope 8/5 follows from a detector of any fixed width beyond 7/10.
There is no one-log Ingham premise in this version. -/
theorem uniformSelbergDensity_eight_fifths_of_detector {b : ℝ}
    (hb : 7 / 10 < b) (hb1 : b < 1) (hd : SlopeTwoDetectorExcess b) :
    UniformSelbergDensity (8 / 5) :=
  (hd.windows hb1).of_strict_overlap (by norm_num) (by norm_num) (by linarith)

#print axioms uniformSelbergDensity_of_two_detectors
#print axioms uniformSelbergDensity_eight_fifths_of_detector

end RiemannResearch.Analysis.ActualZeroOrdinate
