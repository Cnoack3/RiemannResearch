import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.PrimeShiftOrdinateSpacing
import RiemannResearch.Analysis.PrimeThirdMomentIntegral
import RiemannResearch.Analysis.ActualZeroCountNormalization

import RiemannResearch.Analysis.PrimeShiftReversiblePhase
import RiemannResearch.Analysis.PrimeShiftTupleProjection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega


/-!
# The reversible mask on actual zeta ordinates

Source: user-provided reversible tuple argument. Sort all copies in the
upper cutoff, then retain the half-open band. Both sidebands are signed.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

open Zeta23 PrimeWordSampling ActualZeroOrdinate GeneralFrequencyFMZ ZeroOrdinate
  FMZQuantitativeEndpoint OrdinateSpacing

def idx (H : ℝ) : Finset ℕ :=
  (range (Ncount 0 (2 * H))).filter fun i => H < cutoffOrdinate (2 * H) i

def wave (H u : ℝ) := ∑ i ∈ idx H, osc (cutoffOrdinate (2 * H)) u i

theorem re_sum (T u : ℝ) : (ordinateSum T u).re =
    realSum T (fun z => Real.cos (z.im * u)) := by
  rw [ordinateSum, ActualZeroOrdinate.sum, Complex.re_sum, realSum]
  refine sum_congr rfl fun z _ => ?_
  simp [phase, Complex.mul_re, Complex.exp_re, Complex.mul_im, mul_comm]

theorem wave_eq {H : ℝ} (_hH : 0 ≤ H) (u : ℝ) :
    wave H u = (ordinateSum (2 * H) u).re - (ordinateSum H u).re := by
  classical
  have he : cutoff H = (cutoff (2 * H)).filter (fun z => z.im ≤ H) := by
    ext z
    simp only [mem_filter, mem_cutoff]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,by linarith [h.2.2]⟩,h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  let f := fun t : ℝ => if H < t then Real.cos (t * u) else 0
  rw [wave, idx, sum_filter, re_sum, re_sum]
  change (∑ j ∈ range (Ncount 0 (2 * H)), f (cutoffOrdinate (2 * H) j)) = _
  rw [cutoffOrdinate_sum]
  have hc := realSum_eq_copies (2 * H) (fun z => f z.im)
  change realSum _ _ = ∑ c : Copies (2 * H), f (copyOrdinate (2 * H) c) at hc
  rw [← hc, realSum, realSum, realSum, he, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z.im ≤ H
  · simp [f, hz, not_lt.mpr hz]
  · simp [f, hz, lt_of_not_ge hz]

def bandScore (H : ℝ) (n : ℕ) := scale H n * wave H (Real.log n)

theorem band_eq {H : ℝ} (hH : 0 < H) (n : ℕ) :
    bandScore H n = 2 * (signal (2 * H) n).re - (signal H n).re := by
  have he : scale H n = 2 * scale (2 * H) n := by
    unfold scale
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [bandScore, wave_eq hH.le, signal, signal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he]
  ring

def shifted (H : ℝ) (p n : ℕ) : ℝ :=
  scale H p * wave H (Real.log p + ((n : ℝ) - p) / p)

def mask (H : ℝ) (k p : ℕ) :=
  2 * scale H p * couple (idx H) (K (idx H) (fun i => i / k))
    (osc (cutoffOrdinate (2 * H)) (Real.log p)) (osc (cutoffOrdinate (2 * H)) (2 / p))

theorem split_mask (H : ℝ) (p : ℕ) (hp : 2 ≤ p) :
    2 * scale H p * (∑ i ∈ idx H,
        osc (cutoffOrdinate (2 * H)) (Real.log p) i * osc (cutoffOrdinate (2 * H)) (2 / p) i) =
      shifted H p (p + 2) + shifted H p (p - 2) := by
  rw [shifted, shifted, wave, wave, Nat.cast_add, Nat.cast_sub hp, Nat.cast_ofNat,
    add_sub_cancel_left, show (p : ℝ) - 2 - p = -2 by ring, neg_div, ← sub_eq_add_neg,
    ← mul_add, ← sum_add_distrib, mul_comm 2, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [osc, mul_add, mul_sub, Real.cos_add, Real.cos_sub]
  ring

theorem scale_eq {p : ℕ} (hp : 0 < (p : ℝ)) (H : ℝ) :
    scale H p = -(2 * Real.pi) * Real.sqrt p / (H * Real.log p) := by
  rw [scale, Real.exp_half, Real.exp_log hp]

theorem mask_error {H : ℝ} {k p : ℕ} (hH : 0 < H)
    (hp : 2 ≤ p) (hk : 0 < k) :
    |mask H k p - (shifted H p (p + 2) + shifted H p (p - 2))| ≤
      8 * Real.pi * k / (Real.sqrt p * Real.log p) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hl := Real.log_pos hp1
  have hs := Real.sqrt_pos_of_pos hp0
  have tr := consecutive_travel (s := idx H) (N := Ncount 0 (2 * H))
    (cutoffOrdinate_monotone (2 * H)) (cutoffOrdinate_le (2 * H))
    (fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩) hH.le hk
  have bd := couple_bound (s := idx H) (W := K (idx H) (fun i => i / k))
    (cutoffOrdinate (2 * H)) (Real.log p) (2 / p)
    (fun _ hi => K_row _ hi) (fun i _ j _ => K_nonneg _ _ i j)
  rw [mask, ← split_mask H p hp, ← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (bd.trans (mul_le_mul_of_nonneg_left tr (abs_nonneg _))) (abs_nonneg _)).trans ?_
  rw [scale_eq hp0, abs_mul, abs_div, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_pos hs, abs_of_pos (by positivity : 0 < H * Real.log p),
    abs_of_pos (by positivity : 0 < (2 : ℝ) / p), abs_of_pos (by norm_num : (0 : ℝ)<2)]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hp0.le]
  ring

theorem shifted_error {H : ℝ} {p n : ℕ} (hH : 0 < H)
    (hp : 4 ≤ (p : ℝ)) (hd : |(n : ℝ) - p| ≤ 2) :
    |shifted H p n - correction p n * bandScore H n| ≤
      32 * Real.pi * (idx H).card / ((p : ℝ) * Real.sqrt p * Real.log p) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hn1 : 1 < (n : ℝ) := by linarith [(abs_le.mp hd).1]
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := Real.log_pos (show 1 < (p : ℝ) by linarith)
  have hn := Real.log_pos hn1
  have hs := Real.sqrt_pos_of_pos hp0
  have ht := Real.sqrt_pos_of_pos hn0
  have he : correction p n * scale H n = scale H p := by
    rw [scale_eq hp0, scale_eq hn0, correction]
    field_simp
  rw [shifted, bandScore, ← mul_assoc, he, ← mul_sub, abs_mul, wave, wave, ← sum_sub_distrib]
  have hi (i) (hi : i ∈ idx H) : |cutoffOrdinate (2 * H) i| ≤ 2 * H := by
    rw [abs_of_pos (hH.trans (mem_filter.mp hi).2)]
    exact cutoffOrdinate_le _ _
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := idx H) (fun i hi' => cos_shift_error hp hd (hi i hi'))))
    (abs_nonneg _)).trans ?_
  rw [sum_const, nsmul_eq_mul, scale_eq hp0, abs_div, abs_mul, abs_neg,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hs,
    abs_of_pos (by positivity : 0 < H * Real.log p)]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hp0.le]
  ring

end RiemannResearch.Analysis.PrimeShift.Reversible
