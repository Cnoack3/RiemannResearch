/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualRationalFMZDomination
import RiemannResearch.Analysis.ActualRationalFMZRate
import RiemannResearch.Analysis.ActualSelbergDetectorIngham
import RiemannResearch.Analysis.ActualSelbergTransitionWindow
import RiemannResearch.Analysis.ActualSlopeTwoRightWindows
import RiemannResearch.Analysis.ActualUniformRationalLandau
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational FMZ from a compact slope-two detector

Source: user-provided density and FMZ proposal, December 11. The arithmetic
band is the project's RationalLandauMovingBand. The constants below multiply
the density witness at the indicated slope. These witnesses need not agree.
No case infers an endpoint from a family of subcritical constants.
-/

noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The joint contour band implies u ≤ (2/5) log T. One and the same
density constant works for every fixed contour fraction and log power. -/
theorem UniformSelbergDensity.rational_joint_band {a : ℝ}
    (hd : UniformSelbergDensity a) (ha : 2 / 5 < a) :
    ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ (∀ T, H ≤ T → SelbergDensityBound T C a) ∧
      ∀ θ : ℝ, θ < 1 → ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / (a ^ 2 - (2 / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q := by
  obtain ⟨C, H, hC, hH, hd⟩ := hd
  refine ⟨C, H, hC, hH, hd, ?_⟩
  intro θ hθ q
  obtain ⟨L, hL, h⟩ := eventually_rational_ordinate_band_width hθ q
  refine ⟨L, hL, ?_⟩
  filter_upwards [h, eventually_ge_atTop H] with T ht hT
  intro n m hm hmn u hband
  have hu := rational_frequency_bounds hm hmn (le_refl (n : ℝ))
  change 0 < u ∧ u ≤ Real.log n ∧ _ at hu
  apply ht n m hm hmn hband C a (2 / 5) hC (hd T hT) (by norm_num) ha
  rw [abs_of_pos hu.1]
  linarith only [hu.2.1, hband, mul_le_mul_of_nonneg_right hθ.le (Real.log_pos (hH.trans_le hT)).le]

/-- Any subcritical slope in the requested range feeds all centered modes,
including the zero diagonal and the conjugate orientation. -/
theorem eventually_centeredRationalOrdinate_of_detectors {a : ℝ}
    (ha : 4 / 3 < a) (ha2 : a < 2)
    (hd : SlopeTwoDetectorExcess ((3 * a - 2) / 4))
    (hi : DyadicInghamOneLog) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ n → 1 ≤ m →
      ‖centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m‖ ≤
        (K / Real.log T) * rationalModeWeight n m ^ 2 :=
  eventually_centeredRationalOrdinate_remainder_rate (by linarith : 0 < a)
    ((hd.windows (by linarith)).of_ingham_oneLog ha ha2 le_rfl hi)

/-- At the exact 7/10 cutoff, retain the one-log Ingham assumption. -/
theorem rational_FMZ_eight_fifths
    (hd : SlopeTwoDetectorExcess (7 / 10)) (hi : DyadicInghamOneLog) :
    ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ (∀ T, H ≤ T → SelbergDensityBound T C (8 / 5)) ∧
      ∀ θ : ℝ, θ < 1 → ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (5 * C / 6) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q := by
  obtain ⟨C, H, hC, hH, hden, h⟩ :=
    (uniformSelbergDensity_eight_fifths_of_oneLog hd hi).rational_joint_band (by norm_num)
  refine ⟨C, H, hC, hH, hden, ?_⟩
  rw [show 2 * C / (((8 / 5) : ℝ) ^ 2 - (2 / 5) ^ 2) = (5 * C / 6) by ring] at h
  exact h

/-- Conditional FMZ at slope two, keeping the full-strip density premise. -/
theorem rational_FMZ_density_two
    (hd : UniformSelbergDensity 2) :
    ∃ C H : ℝ, 0 ≤ C ∧ 1 < H ∧ (∀ T, H ≤ T → SelbergDensityBound T C 2) ∧
      ∀ θ : ℝ, θ < 1 → ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (25 * C / 48) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q := by
  obtain ⟨C, H, hC, hH, hden, h⟩ :=
    (hd).rational_joint_band (by norm_num)
  refine ⟨C, H, hC, hH, hden, ?_⟩
  rw [show 2 * C / ((2 : ℝ) ^ 2 - (2 / 5) ^ 2) = (25 * C / 48) by ring] at h
  exact h

/-- Endpoint FMZ for arbitrary rational modes, explicitly conditional
on both the compact detector and the right-strip window estimate. -/
theorem eventually_centeredRationalOrdinate_of_slopeTwo_right_windows {b : ℝ}
    (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    (hdet : SlopeTwoDetectorExcess b) (hr : SlopeTwoRightWindows b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ,
      1 ≤ n → 1 ≤ m →
      ‖centeredRationalOrdinate T n m / (T : ℂ) - rationalFMZMain n m‖ ≤
        (K / Real.log T) * rationalModeWeight n m ^ 2 :=
  eventually_centeredRationalOrdinate_remainder_rate (by norm_num : (0 : ℝ) < 2)
    (uniformSelbergDensity_two_of_detector_right_windows hb hb1 hdet hr)

#print axioms rational_FMZ_eight_fifths
#print axioms rational_FMZ_density_two
#print axioms eventually_centeredRationalOrdinate_of_slopeTwo_right_windows

end RiemannResearch.Analysis.ActualZeroOrdinate
