/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotShiftDifferences
import RiemannResearch.Analysis.ConreyBaluyotMovingTaper
import RiemannResearch.Analysis.ConreyBaluyotLocalPairs
import RiemannResearch.Analysis.AdjacentIntervalEnergy

/-!
# Comparing the tapered and sharp moving cutoffs

The cutoff ⌈8T⌉ N and the tapered cutoff at T³ N yield polynomials
that are uniformly close on this block. Both local majorants use the
same kernel. The pointwise comparison concerns the block only, and
does not identify the two local sums over different sets of indices.
-/
noncomputable section
open Complex Filter Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot

/-- The two forms of the adjacent-interval kernel agree identically. -/
theorem haar_eq_adjacent (x : ℝ) : HaarLogWindow.kernel x = AdjacentInterval.kernel x := by
  have aux (t : ℝ) (ht : 0 ≤ t) : HaarLogWindow.kernel t = AdjacentInterval.kernel t := by
    unfold HaarLogWindow.kernel AdjacentInterval.kernel TentFourierIntegral.tent
      AdjacentInterval.tent
    rw [abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ t + 1),
      max_eq_right (by linarith : 1 - (t + 1) ≤ 0)]
    by_cases h : t ≤ 1
    · rw [abs_of_nonpos (by linarith : t - 1 ≤ 0), max_eq_left (by linarith : 0 ≤ 1 - t),
        max_eq_left (by linarith : 0 ≤ 2 - t), max_eq_left (by linarith : 0 ≤ 1 - -(t - 1))]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - 1), max_eq_right (by linarith : 1 - t ≤ 0),
        show 1 - (t - 1) = 2 - t by ring]
      ring
  rcases le_total 0 x with h | h
  · exact aux x h
  · have he := aux (-x) (neg_nonneg.mpr h)
    unfold HaarLogWindow.kernel AdjacentInterval.kernel TentFourierIntegral.tent
      AdjacentInterval.tent at he ⊢
    rw [abs_neg, show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring,
      abs_neg, abs_neg] at he
    linarith only [he]

/-- The short polynomial and the existing long taper agree up to an error
smaller than any fixed inverse logarithmic power on the whole interval. -/
theorem movingHigh_sub_band {B : ℝ} (hB : 0 < B) (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ∀ t ∈ Icc (T / 2) T,
        ‖movingHigh T k t - movingBand T k t‖ * (Real.log T) ^ A ≤ 104 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), movingProduct_split hB, movingTail_split hB,
    movingRemote_sq_log_saving hB (A + A), movingTaper_error hB A] with T ht hp hs hr he
  intro k hk hb t hi
  have hl := Real.log_pos ht
  have h1 : ‖movingRemote T k t‖ * (Real.log T) ^ A ≤ 52 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, sq (Real.log T ^ A), ← Real.rpow_add hl]
    have h := Real.exp_le_one_iff.mpr (show -2 * (k : ℝ) ≤ 0 by
      linarith only [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    linarith only [hr k hk hb t hi, h]
  have hid : movingHigh T k t - movingBand T k t =
      movingRemote T k t - (movingProduct T k t - 1 - movingTaper T k t) := by
    rw [hp k hk hb t, hs k hk hb t, movingHigh]
    ring
  rw [hid]
  have h := mul_le_mul_of_nonneg_right
    (norm_sub_le (movingRemote T k t) (movingProduct T k t - 1 - movingTaper T k t))
    (Real.rpow_nonneg hl.le A)
  linarith only [h, h1, he k hk hb t hi]

/-- The same ordered local-pair functional, evaluated on the shorter,
untapered band. -/
theorem bandShifts_eq_localPairs {T : ℝ} (ht : 2 ≤ T) (k : ℕ) :
    bandShifts T k 0 = AdjacentInterval.localPairs (movingBandSet T k) (scaledLog T)
      (fun n => (movingBandCoeff T k n).re) := by
  have him (n : ℕ) : (movingBandCoeff T k n).im = 0 := by
    unfold movingBandCoeff centeredProductCoeff
    split_ifs <;> simp
  unfold bandShifts AdjacentInterval.localPairs
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Finset.sum_erase_add _ _ hm, Finset.sum_filter]
  simp only [sub_self, abs_zero, Nat.cast_zero, lt_self_iff_false, false_and, if_false, add_zero]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hne, hn'⟩ := Finset.mem_erase.mp hn
  have hfreq : scaledLog T m - scaledLog T n = -(T * (Real.log n - Real.log m)) := by
    unfold scaledLog
    ring
  have he : AdjacentInterval.kernel (scaledLog T m - scaledLog T n) =
      HaarLogWindow.kernel (T * (Real.log n - Real.log m)) := by
    rw [← haar_eq_adjacent, hfreq]
    simp [HaarLogWindow.kernel, TentFourierIntegral.tent]
  rw [he, hfreq, abs_neg]
  by_cases hf : |T * (Real.log n - Real.log m)| < 2
  · have hp : 0 < |(n : ℝ) - m| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    rw [if_pos ⟨hp, shortShift_le ht hm hn' hf, hf⟩, if_pos hf]
    simp [shiftEntry, Complex.star_def, Complex.mul_re, him]
  · rw [if_neg (fun h => hf h.2.2), if_neg hf]

/-- Exact equivalence within the sufficient adjacent-interval criterion. -/
theorem moving_shortShifts_iff_differences {B : ℝ} (hB : 0 < B) :
    MovingShortShiftUpper B 0 ↔ MovingDifferenceUpper B := by
  rw [← moving_linearShifts_iff_differences hB]
  obtain ⟨V, hV⟩ := eventually_atTop.mp (linearShifts_log_saving hB 0)
  constructor
  · rintro ⟨K, U, hK, hh⟩
    refine ⟨(K + 11840 * (4 * Real.exp 2 + 4)) / 2, max U V, by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hu, hv⟩ := max_le_iff.mp ht
    have he := hV T hv k hk hb
    rw [Real.rpow_zero, mul_one] at he
    linarith only [(abs_le.mp he).1, hh T hu hd k hk hb]
  · rintro ⟨K, U, hK, hh⟩
    refine ⟨2 * K + 11840 * (4 * Real.exp 2 + 4), max U V, by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hu, hv⟩ := max_le_iff.mp ht
    have he := hV T hv k hk hb
    rw [Real.rpow_zero, mul_one] at he
    linarith only [(abs_le.mp he).2, hh T hu hd k hk hb]

end RiemannResearch.Analysis.ConreyBaluyot
