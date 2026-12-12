/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualMovingSlopeTwoDetector
import RiemannResearch.Analysis.ActualMovingDetectorOverlap
import RiemannResearch.Analysis.ActualCompactDetectorFMZ
import RiemannResearch.Analysis.ActualInghamSharpDensity
import RiemannResearch.Analysis.ActualSelbergIngham
import RiemannResearch.Analysis.RationalLandauMovingBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational FMZ from a logarithmically shrinking detector

Source: user-provided FMZ and Selberg detector proposal. On the far
strip the verified Ingham exponent is bounded by 1 - 4t/3 and its log
power by 4. The open joint contour band permits retaining exponent 2/5.
The original outer argument pays for q+4 logarithms. The improved
overlap proof uses the sharper log power three and freezes the count
at the end of the short strip. Only the inner dyadic excess
remains an input. The result does not assert full-strip density two.
-/

noncomputable section
open Set Filter
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The width parameter for a requested inverse-log power. -/
def fmzDetectorWidth (q : ℕ) : ℝ := 15 * ((q : ℝ) + 4) / 14

theorem fmzDetectorWidth_one : fmzDetectorWidth 1 = 75 / 14 := by
  norm_num [fmzDetectorWidth]

/-- Beyond the moving cutoff, Ingham alone gives a 2/5 exponential
tail with the inverse logarithmic power needed by the contour. -/
theorem eventually_fmz_outer_tail (q : ℕ) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      fmzDetectorWidth q * Real.log (Real.log T) ≤ t * Real.log T →
      strictTail T t ≤ 2 * F * T / (Real.log T) ^ q *
        Real.exp (-(2 / 5 * Real.log T) * t) := by
  obtain ⟨F, hF, hi⟩ := exists_ingham_density_sharp_log_profile
  refine ⟨F, hF, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 16),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hL
  intro t ht hcut
  have ht0 := (Real.exp_pos 16).trans_le hT
  have hl := zero_lt_one.trans_le hL
  let σ := 1 / 2 + t
  have hs : σ ∈ Icc (1 / 2 : ℝ) 1 := by
    unfold σ
    constructor <;> linarith only [ht.1, ht.2]
  let r := 3 * (1 - σ) / (2 - σ)
  have hr : r ≤ 1 - 4 / 3 * t := by
    have h := ingham_exponent_add_gap_le (a := 4 / 3) (η := 0) le_rfl le_rfl
      (σ := σ) ⟨by simpa using hs.1, hs.2⟩
    unfold r
    unfold σ at h ⊢
    linarith only [h]
  have hk : (Real.log T) ^ ((3 : ℝ) + r) ≤ (Real.log T) ^ (4 : ℕ) := by
    apply (Real.rpow_le_rpow_of_exponent_le hL (show 3 + r ≤ (4 : ℝ) by
      linarith only [hr, ht.1])).trans_eq
    norm_cast
  have hpay : T ^ r * (Real.log T) ^ (4 : ℕ) * (Real.log T) ^ q ≤
      T * Real.exp (-(2 / 5 * Real.log T) * t) := by
    rw [Real.rpow_def_of_pos ht0, ← Real.rpow_natCast _ 4, ← Real.rpow_natCast _ q,
      Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hl, ← Real.exp_add, ← Real.exp_add,
      show T * Real.exp (-(2 / 5 * Real.log T) * t) =
        Real.exp (Real.log T + -(2 / 5 * Real.log T) * t) by
          rw [Real.exp_add, Real.exp_log ht0]]
    apply Real.exp_le_exp.mpr
    unfold fmzDetectorWidth at hcut
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hr hl.le, hcut]
  rw [strictTail_eq_twice_right T t ht.1]
  have hu : rightStrictTail T t ≤ F * T ^ r * (Real.log T) ^ (4 : ℕ) :=
    ((rightStrictTail_le_inclusive T t).trans (hi T hT σ hs)).trans
      (mul_le_mul_of_nonneg_left hk (by positivity))
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hl q)).mpr
  linarith only [mul_le_mul_of_nonneg_left hpay hF.le]

private theorem moving_component_bound {u L a w K : ℝ}
    (hK : 0 ≤ K) (hL : 0 < L) (hw : 0 ≤ w) (ha : w < a) (hu : |u| ≤ w * L) :
    K * u ^ 2 / ((a * L) ^ 2 - u ^ 2) ≤ K * u ^ 2 / ((a ^ 2 - w ^ 2) * L ^ 2) := by
  have hd : 0 < a ^ 2 - w ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ ha hw (by decide))
  have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs] at hs
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hs])

theorem fmzOverlapWidth_le (q : ℕ) : fmzOverlapWidth q ≤ fmzDetectorWidth q := by
  unfold fmzOverlapWidth fmzDetectorWidth
  linarith only [Nat.cast_nonneg (α := ℝ) q]

/-- Any fixed frequency fraction w < 2/5 retains the sharper coefficient
at w. The outer contribution is uniform over the whole frequency band. -/
theorem MovingSlopeTwoExcess.horizontal_overlap {q : ℕ} {B : ℝ}
    (hd : MovingSlopeTwoExcess B) (hmin : fmzOverlapWidth q ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ B * Real.log (Real.log T) →
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ w : ℝ, 0 ≤ w → w < 2 / 5 → ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
        ∀ u : ℝ, |u| ≤ w * Real.log T →
          ‖(ordinateSum T u - landauSum T u) / (T : ℂ)‖ ≤
            (2 * C / (4 - w ^ 2)) * u ^ 2 / Real.log T + D / (Real.log T) ^ q := by
  have hW : 0 ≤ B := (show 0 ≤ fmzOverlapWidth q by unfold fmzOverlapWidth; positivity).trans hmin
  obtain ⟨C, hC, hc⟩ := hd.count hW
  obtain ⟨F, hF, hf⟩ := (hd.mono hmin).fmz_outer
  refine ⟨C, hC, hc, ?_⟩
  intro w hw hw'
  have hden : 0 < (2 / 5 : ℝ) ^ 2 - w ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hw' hw (by decide))
  refine ⟨2 * F * w ^ 2 / ((2 / 5) ^ 2 - w ^ 2), by positivity, ?_⟩
  filter_upwards [hc, hf, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (moving_ratio_tendsto_zero B).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 4)] with T hnear hfar hT hL hcap
  have hlog := Real.log_nonneg hL
  intro u hu
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  have htail : ∀ t ∈ Icc (0 : ℝ) (1 / 2), strictTail T t ≤
      2 * C * T * Real.log T * Real.exp (-(2 * Real.log T) * t) +
      2 * F * T / (Real.log T) ^ q * Real.exp (-(2 / 5 * Real.log T) * t) := by
    intro t ht'
    rcases le_total (t * Real.log T) (B * Real.log (Real.log T)) with h | h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [strictTail_eq_twice_right T t ht'.1]
      rw [← mul_div_assoc] at hcap
      have htq := ((le_div_iff₀ hl).mpr h).trans hcap
      have hi := hnear (1 / 2 + t) ⟨by linarith only [ht'.1], by linarith only [htq]⟩
        (by rw [show 1 / 2 + t - 1 / 2 = t by ring]; exact h)
      have hs := mul_le_mul_of_nonneg_left ((rightStrictTail_le_inclusive T t).trans hi)
        (by norm_num : (0 : ℝ) ≤ 2)
      apply hs.trans_eq
      rw [show 2 * (1 - (1 / 2 + t)) = 1 - 2 * (1 / 2 + t - 1 / 2) by ring,
        mul_assoc C, selberg_power_kernel_eq_exp T 2 _ ht, show 1 / 2 + t - 1 / 2 = t by ring]
      ring
    · exact le_add_of_nonneg_of_le (by positivity) (hfar t ht'
        ((mul_le_mul_of_nonneg_right hmin hlog).trans h))
  have h₂ := hu.trans_lt (mul_lt_mul_of_pos_right hw' hl)
  have h₁ : |u| < 2 * Real.log T := by linarith only [h₂, hl]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  apply (ordinate_landau_error_of_two_tails
    (K := 2 * C * T * Real.log T) (F := 2 * F * T / (Real.log T) ^ q)
    (by positivity) (by positivity) h₁ h₂ htail).trans
  rw [add_mul]
  apply add_le_add
  · apply (moving_component_bound (K := 2 * C * T * Real.log T)
      (by positivity) hl hw (by linarith : w < 2) hu).trans
    exact le_of_eq (by norm_num; field_simp <;> ring)
  · apply (moving_component_bound (K := 2 * F * T / (Real.log T) ^ q)
      (by positivity) hl hw hw' hu).trans
    have hs := pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [sq_abs] at hs
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
      (by positivity)).trans
    exact le_of_eq (by field_simp <;> ring)

/-- A single shrinking detector suffices for the q-th inverse-logarithmic
accuracy at every fixed joint contour fraction. The implicit error
constant may depend on θ. The count constant does not. -/
theorem rational_FMZ_with_overlap {q : ℕ} {B : ℝ}
    (hd : MovingSlopeTwoExcess B) (hmin : fmzOverlapWidth q ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ B * Real.log (Real.log T) →
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / (4 - (2 * θ / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q := by
  obtain ⟨C, hC, hc, h⟩ := hd.horizontal_overlap hmin
  refine ⟨C, hC, hc, ?_⟩
  intro θ hθ0 hθ
  obtain ⟨D, hD, hd'⟩ := h (2 * θ / 5) (by positivity) (by linarith)
  obtain ⟨L, hL, hl⟩ := eventually_rational_landau_error_height_ratio_band θ hθ q
  refine ⟨D + L, by positivity, ?_⟩
  filter_upwards [hd', hl, eventually_gt_atTop (1 : ℝ)] with T ht hland hT
  intro n m hm hmn u hband
  have hu := rational_frequency_bounds hm hmn (le_refl (n : ℝ))
  change 0 < u ∧ u ≤ Real.log n ∧ _ at hu
  have hw : |u| ≤ (2 * θ / 5) * Real.log T := by
    rw [abs_of_pos hu.1]
    linarith only [hu.2.1, hband]
  rw [rational_ordinate_remainder_eq (zero_lt_one.trans hT)]
  apply (norm_add_le _ _).trans
  apply (add_le_add (ht u hw) (hland n m hm hmn hband)).trans_eq
  ring

/-- Any fixed frequency fraction w < 2/5 retains the sharper coefficient
at w. The outer contribution is uniform over the whole frequency band. -/
theorem MovingSlopeTwoExcess.horizontal {q : ℕ} (hd : MovingSlopeTwoExcess (fmzDetectorWidth q)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ fmzDetectorWidth q * Real.log (Real.log T) →
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ w : ℝ, 0 ≤ w → w < 2 / 5 → ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
        ∀ u : ℝ, |u| ≤ w * Real.log T →
          ‖(ordinateSum T u - landauSum T u) / (T : ℂ)‖ ≤
            (2 * C / (4 - w ^ 2)) * u ^ 2 / Real.log T + D / (Real.log T) ^ q :=
  hd.horizontal_overlap (fmzOverlapWidth_le q)

/-- A single shrinking detector suffices for the q-th inverse-logarithmic
accuracy at every fixed joint contour fraction. The implicit error
constant may depend on θ. The count constant does not. -/
theorem rational_FMZ_moving_detector {q : ℕ} (hd : MovingSlopeTwoExcess (fmzDetectorWidth q)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ fmzDetectorWidth q * Real.log (Real.log T) →
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / (4 - (2 * θ / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q :=
  rational_FMZ_with_overlap hd (fmzOverlapWidth_le q)

/-- The original width supports five inverse logarithms and global slope
100/89 simultaneously. Both conclusions use the same detector. -/
theorem moving_fmz_75_14 (hd : MovingSlopeTwoExcess (75 / 14)) :
    UniformSelbergDensity (100 / 89) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ (75 / 14 : ℝ) * Real.log (Real.log T) →
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / (4 - (2 * θ / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ 5 :=
  ⟨hd.density_100_div_89, rational_FMZ_with_overlap (q := 5) hd (by norm_num [fmzOverlapWidth])⟩

/-- The inverse-log target only requires the shorter strip. -/
theorem moving_fmz_13_7 (hd : MovingSlopeTwoExcess (13 / 7)) :
    UniformSelbergDensity (13 / 15) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ (13 / 7 : ℝ) * Real.log (Real.log T) →
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / (4 - (2 * θ / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ 1 :=
  ⟨hd.thirteen_fifteenths, rational_FMZ_with_overlap (q := 1) hd fmzOverlapWidth_one.le⟩

/-- Retain the u² / log T factor from both tails. The second coefficient
now decays on the smaller moving strip as soon as r is positive. -/
theorem MovingSlopeTwoExcess.horizontal_relative {B : ℝ}
    (hd : MovingSlopeTwoExcess B) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ B * Real.log (Real.log T) →
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ w a r : ℝ, 0 ≤ w → w < a → a ≤ 4 / 3 →
        a * (3 * (B + 1) / 2) + r ≤ 2 * B →
        ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ, |u| ≤ w * Real.log T →
          ‖(ordinateSum T u - landauSum T u) / (T : ℂ)‖ ≤
            (2 * C / (4 - w ^ 2) + D * Real.exp (-r * Real.log (Real.log T))) *
              u ^ 2 / Real.log T := by
  obtain ⟨C,hC,hc⟩ := hd.count hB
  refine ⟨C,hC,hc,?_⟩
  intro w a r hw hwa ha har
  obtain ⟨F,hF,hf⟩ := hd.overlap hB (hw.trans hwa.le) ha har (by linarith only [har])
  have hden := sub_pos.mpr (pow_lt_pow_left₀ hwa hw (by decide : 2 ≠ 0))
  refine ⟨2 * F / (a ^ 2 - w ^ 2),by positivity,?_⟩
  filter_upwards [hc,hf,eventually_gt_atTop (1 : ℝ),
    (moving_ratio_tendsto_zero B).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 4)] with T hnear hfar hT hcap
  intro u hu
  have ht := zero_lt_one.trans hT
  have hl := Real.log_pos hT
  let E := Real.exp (-r * Real.log (Real.log T))
  have hE : 0 < E := Real.exp_pos _
  have htail : ∀ t ∈ Icc (0 : ℝ) (1 / 2), strictTail T t ≤
      2 * C * T * Real.log T * Real.exp (-(2 * Real.log T) * t) +
      2 * F * T * Real.log T * E * Real.exp (-(a * Real.log T) * t) := by
    intro t ht'
    rcases le_total (t * Real.log T) (B * Real.log (Real.log T)) with h | h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [strictTail_eq_twice_right T t ht'.1]
      rw [← mul_div_assoc] at hcap
      have htq := ((le_div_iff₀ hl).mpr h).trans hcap
      have hi := hnear (1 / 2 + t) ⟨by linarith only [ht'.1], by linarith only [htq]⟩
        (by rw [show 1 / 2 + t - 1 / 2 = t by ring]; exact h)
      have hs := mul_le_mul_of_nonneg_left ((rightStrictTail_le_inclusive T t).trans hi)
        (by norm_num : (0 : ℝ) ≤ 2)
      apply hs.trans_eq
      rw [show 2 * (1 - (1 / 2 + t)) = 1 - 2 * (1 / 2 + t - 1 / 2) by ring,
        mul_assoc C, selberg_power_kernel_eq_exp T 2 _ ht, show 1 / 2 + t - 1 / 2 = t by ring]
      ring
    · apply le_add_of_nonneg_of_le (by positivity)
      have hb := hfar (1 / 2 + t) ⟨by linarith only [ht'.1], by linarith only [ht'.2]⟩
        (by rw [show 1 / 2 + t - 1 / 2 = t by ring]; exact h)
      rw [strictTail_eq_twice_right T t ht'.1]
      apply (mul_le_mul_of_nonneg_left ((rightStrictTail_le_inclusive T t).trans hb)
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      rw [show 1 / 2 + t - 1 / 2 = t by ring, sub_eq_add_neg, Real.exp_add]
      unfold E
      rw [neg_mul r]
      ring
  have h₂ := hu.trans_lt (mul_lt_mul_of_pos_right hwa hl)
  have h₁ : |u| < 2 * Real.log T :=
    hu.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hwa,ha]) hl)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  apply (div_le_iff₀ ht).mpr
  apply (ordinate_landau_error_of_two_tails
    (K := 2 * C * T * Real.log T) (F := 2 * F * T * Real.log T * E)
    (by positivity) (by positivity) h₁ h₂ htail).trans
  apply (add_le_add
    (moving_component_bound (K := 2 * C * T * Real.log T)
      (by positivity) hl hw (by linarith : w < 2) hu)
    (moving_component_bound (K := 2 * F * T * Real.log T * E)
      (by positivity) hl hw hwa hu)).trans_eq
  unfold E
  norm_num
  field_simp
  <;> ring

/-- A width independent of the chosen inverse-log power q. The
quadratic coefficient has an additional vanishing correction of order
(log T)^(-3(1-θ)/7). This does not assert the 75/14 detector. -/
theorem moving_fmz_3_7 (hd : MovingSlopeTwoExcess (3 / 7)) :
    UniformSelbergDensity (2 / 5) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ (3 / 7 : ℝ) * Real.log (Real.log T) →
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ D : ℝ, 0 ≤ D ∧
        ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / (4 - (2 * θ / 5) ^ 2) +
              D * Real.exp (-(3 * (1 - θ) / 7) * Real.log (Real.log T))) *
              u ^ 2 / Real.log T + L / (Real.log T) ^ q := by
  obtain ⟨C,hC,hnear,h⟩ := hd.horizontal_relative (by norm_num)
  refine ⟨hd.uniform_overlap (d := 15 / 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),C,hC,hnear,?_⟩
  intro θ hθ0 hθ
  obtain ⟨D,hD,htail⟩ := h (2 * θ / 5) ((1 + θ) / 5) (3 * (1 - θ) / 7)
    (by positivity) (by linarith) (by linarith) (by linarith)
  refine ⟨D,hD,?_⟩
  intro q
  obtain ⟨L,hL,hl⟩ := eventually_rational_landau_error_height_ratio_band θ hθ q
  refine ⟨L,hL,?_⟩
  filter_upwards [htail,hl,eventually_gt_atTop (1 : ℝ)] with T ht hland hT
  intro n m hm hmn u hband
  have hu := rational_frequency_bounds hm hmn (le_refl (n : ℝ))
  change 0 < u ∧ u ≤ Real.log n ∧ _ at hu
  have hw : |u| ≤ (2 * θ / 5) * Real.log T := by
    rw [abs_of_pos hu.1]
    linarith only [hu.2.1, hband]
  rw [rational_ordinate_remainder_eq (zero_lt_one.trans hT)]
  exact (norm_add_le _ _).trans (add_le_add (ht u hw) (hland n m hm hmn hband))

#print axioms moving_fmz_3_7

/-- Any fixed positive allowance on the near-line count constant
absorbs the relative correction at each fixed θ. The allowance is
chosen before θ and q, and the height threshold can depend on both. -/
theorem rational_FMZ_three_sevenths (hd : MovingSlopeTwoExcess (3 / 7)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) (3 / 4 : ℝ),
        (σ - 1 / 2) * Real.log T ≤ (3 / 7 : ℝ) * Real.log (Real.log T) →
        rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * Real.log T) ∧
      ∀ δ : ℝ, 0 < δ → ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
        ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * (C + δ) / (4 - (2 * θ / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q := by
  obtain ⟨C,hC,hc,h⟩ := (moving_fmz_3_7 hd).2
  refine ⟨C,hC,hc,?_⟩
  intro δ hδ θ hθ0 hθ q
  obtain ⟨D,_,hD⟩ := h θ hθ0 hθ
  obtain ⟨L,hL,hl⟩ := hD q
  have hden : 0 < 4 - (2 * θ / 5) ^ 2 := by
    nlinarith only [pow_lt_pow_left₀ (by linarith only [hθ] : 2 * θ / 5 < 2)
      (by positivity) (by decide : 2 ≠ 0)]
  have hlim := Real.tendsto_exp_atBot.comp
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop_of_neg
      (show -(3 * (1 - θ) / 7) < 0 by linarith only [hθ]))
  have he := (hlim.const_mul D).eventually_le_const
    (show D * 0 < 2 * δ / (4 - (2 * θ / 5) ^ 2) by rw [mul_zero]; positivity)
  refine ⟨L,hL,?_⟩
  filter_upwards [hl,he,eventually_gt_atTop (1 : ℝ)] with T hT heT ht
  intro n m hm hmn u hband
  apply (hT n m hm hmn hband).trans
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (Real.log_pos ht).le
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change D * Real.exp (-(3 * (1 - θ) / 7) * Real.log (Real.log T)) ≤ _ at heT
  rw [mul_add 2 C δ, add_div]
  exact add_le_add le_rfl heT

#print axioms rational_FMZ_three_sevenths

#print axioms moving_fmz_75_14
#print axioms moving_fmz_13_7
#print axioms eventually_fmz_outer_tail
#print axioms rational_FMZ_moving_detector

end RiemannResearch.Analysis.ActualZeroOrdinate
