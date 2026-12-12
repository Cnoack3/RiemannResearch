/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotShortShifts
import RiemannResearch.Analysis.HaarLogWindow
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff

/-!
# Linearizing the short logarithmic shifts

Orient each pair so m is larger. On the support, replacing T log(m/n)
by T (m-n)/m costs at most 8/T in the argument. Absolute summation of
this error costs O(N/T) times the full coefficient square sum. This
has arbitrary logarithmic savings, uniformly in the integer depth.
-/

noncomputable section
open Complex Filter Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open HaarLogWindow TentFourierIntegral

private theorem kernel_even (x : ℝ) : kernel (-x) = kernel x := by
  simp [kernel, tent]

private theorem kernel_lip {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    |kernel y - kernel x| ≤ 5 * (y - x) := by
  have aux (a : ℝ) : tent a y ≤ tent a x ∧ tent a x ≤ tent a y + (y - x) := by
    unfold tent
    rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)]
    constructor
    · exact max_le_max (by linarith) le_rfl
    · apply max_le
      · linarith only [le_max_left (a - y) (0 : ℝ)]
      · linarith only [h, le_max_right (a - y) (0 : ℝ)]
  rw [kernel, kernel, abs_le]
  constructor <;> linarith only [(aux 1).1, (aux 1).2, (aux 2).1, (aux 2).2, h]

theorem linear_kernel_error {T a b : ℝ} (ht : 4 ≤ T) (hb : 0 < b) (ha : b ≤ a) :
    |kernel (T * (Real.log a - Real.log b)) - kernel (T * (a - b) / a)| ≤ 40 / T := by
  have ht0 : 0 < T := by linarith
  have ha0 := hb.trans_le ha
  have hlo : T * (a - b) / a ≤ T * (Real.log a - Real.log b) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha0)
    rw [Real.log_div hb.ne' ha0.ne', le_sub_iff_add_le, le_div_iff₀ ha0] at h
    rw [div_le_iff₀ ha0]
    linarith only [mul_le_mul_of_nonneg_left h ht0.le]
  have hhi : T * (Real.log a - Real.log b) ≤ T * (a - b) / b := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
    rw [Real.log_div ha0.ne' hb.ne', le_sub_iff_add_le, le_div_iff₀ hb] at h
    rw [le_div_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left h ht0.le]
  have hx : 0 ≤ T * (a - b) / a := div_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr ha)) ha0.le
  by_cases he : 2 ≤ T * (a - b) / a
  · rw [kernel_vanish ((he.trans hlo).trans (le_abs_self _)),
      kernel_vanish (he.trans (le_abs_self _)), sub_self, abs_zero]
    positivity
  have hu := (div_lt_iff₀ ha0).mp (lt_of_not_ge he)
  have h2 : a ≤ 2 * b := by
    linarith only [hu, mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr ha)]
  have hdiff : T * (a - b) / b - T * (a - b) / a ≤ 8 / T := by
    rw [div_sub_div _ _ hb.ne' ha0.ne', div_le_div_iff₀ (by positivity) ht0]
    have hq := pow_le_pow_left₀ (mul_nonneg ht0.le (sub_nonneg.mpr ha)) hu.le 2
    linarith only [hq, mul_le_mul_of_nonneg_left h2 ha0.le]
  apply (kernel_lip hx hlo).trans
  linarith only [hhi, hdiff, show (40 : ℝ) / T = 5 * (8 / T) by ring]

private theorem entry_swap (T : ℝ) (k m n : ℕ) :
    shiftEntry T k n m = shiftEntry T k m n := by
  unfold shiftEntry
  rw [show T * (Real.log m - Real.log n) = -(T * (Real.log n - Real.log m)) by ring,
    kernel_even]
  simp only [Complex.star_def, mul_re, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

def orderedShift (T : ℝ) (k m n : ℕ) : ℝ :=
  if n < m then shiftEntry T k m n else 0

theorem bandShifts_zero_ordered {T : ℝ} (ht : 2 ≤ T) (k : ℕ) :
    bandShifts T k 0 =
      2 * ∑ m ∈ movingBandSet T k, ∑ n ∈ movingBandSet T k, orderedShift T k m n := by
  let S := movingBandSet T k
  have he : bandShifts T k 0 = ∑ m ∈ S, ∑ n ∈ S,
      (orderedShift T k m n + orderedShift T k n m) := by
    unfold bandShifts
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro n hn
    rw [orderedShift, orderedShift, entry_swap T k m n, Nat.cast_zero]
    by_cases hf : |T * (Real.log n - Real.log m)| < 2
    · have hd := shortShift_le ht hm hn hf
      rcases lt_trichotomy n m with h | h | h
      · have hp : 0 < |(n : ℝ) - m| :=
          abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_lt.mpr h).ne)
        rw [if_pos ⟨hp, hd, hf⟩, if_pos h, if_neg (not_lt.mpr h.le), add_zero]
      · subst n
        simp
      · have hp : 0 < |(n : ℝ) - m| :=
          abs_pos.mpr (sub_ne_zero.mpr (Nat.cast_lt.mpr h).ne')
        rw [if_pos ⟨hp, hd, hf⟩, if_neg (not_lt.mpr h.le), if_pos h, zero_add]
    · have hz : shiftEntry T k m n = 0 := by simp [shiftEntry, kernel_vanish (le_of_not_gt hf)]
      simp [hz]
  rw [he]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun m n => orderedShift T k n m), two_mul]

/-- The integer shift h = m - n has a piecewise linear, signed weight. -/
def linearEntry (T : ℝ) (k m n : ℕ) : ℝ :=
  if n < m ∧ |(n : ℝ) - m| ≤ ((18 * movingLength T k : ℕ) : ℝ) then
    (movingBandCoeff T k m * star (movingBandCoeff T k n)).re *
      kernel (T * ((m : ℝ) - n) / m)
  else 0

def linearShifts (T : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ movingBandSet T k, ∑ n ∈ movingBandSet T k, linearEntry T k m n

private theorem entry_linear_error {T : ℝ} (ht : 4 ≤ T) {k m n : ℕ}
    (hm : m ∈ movingBandSet T k) (hn : n ∈ movingBandSet T k) :
    |orderedShift T k m n - linearEntry T k m n| ≤
      40 / T * (if |(n : ℝ) - m| ≤ ((18 * movingLength T k : ℕ) : ℝ) then
        ‖movingBandCoeff T k m‖ ^ 2 + ‖movingBandCoeff T k n‖ ^ 2 else 0) := by
  have ht0 : 0 < T := by linarith
  unfold orderedShift linearEntry
  by_cases hd : |(n : ℝ) - m| ≤ ((18 * movingLength T k : ℕ) : ℝ)
  · rw [if_pos hd]
    by_cases h : n < m
    · rw [if_pos h, if_pos ⟨h, hd⟩, shiftEntry, Complex.mul_re, ofReal_re, ofReal_im,
        mul_zero, sub_zero, ← mul_sub, abs_mul]
      rw [show T * (Real.log n - Real.log m) = -(T * (Real.log m - Real.log n)) by ring,
        kernel_even, mul_comm]
      have hn0 : 0 < (n : ℝ) :=
        Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1)
      apply mul_le_mul (linear_kernel_error ht hn0 (Nat.cast_le.mpr h.le)) _
        (abs_nonneg _) (by positivity)
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul, norm_star]
      linarith only [sq_nonneg (‖movingBandCoeff T k m‖ - ‖movingBandCoeff T k n‖),
        sq_nonneg ‖movingBandCoeff T k m‖, sq_nonneg ‖movingBandCoeff T k n‖]
    · rw [if_neg h, if_neg (fun hh => h hh.1), sub_self, abs_zero]
      positivity
  · have hf : 2 ≤ |T * (Real.log n - Real.log m)| := by
      by_contra! hf
      apply hd
      push_cast
      exact (shortShift_le (by linarith) hm hn hf).le
    have he : shiftEntry T k m n = 0 := by simp [shiftEntry, kernel_vanish hf]
    push_cast at hd
    simp [he, hd]

theorem linearShifts_error {T : ℝ} (ht : 4 ≤ T) (k : ℕ) :
    |bandShifts T k 0 - 2 * linearShifts T k| ≤
      2 * (40 / T) * (2 * (2 * ((18 * movingLength T k : ℕ) : ℝ) + 1)) *
        ∑ n ∈ movingBandSet T k, ‖movingBandCoeff T k n‖ ^ 2 := by
  have ht0 : 0 < T := by linarith
  rw [bandShifts_zero_ordered (by linarith) k, linearShifts, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (bandNear_majorant T k (18 * movingLength T k)) (by positivity : 0 ≤ 40 / T))
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun n hn => entry_linear_error ht hm hn

theorem linearShifts_log_saving {B : ℝ} (hB : 0 < B) (A : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |bandShifts T k 0 - 2 * linearShifts T k| * (Real.log T) ^ A ≤
        11840 * (4 * Real.exp 2 + 4) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingBandDiagonal_bound hB, movingLength_bounds hB,
    eventually_movingClip_short hB A, eventually_ge_atTop (4 : ℝ)] with T hd hl hc ht
  intro k hk hb
  have ht0 : 0 < T := by linarith
  have hp : 0 ≤ (Real.log T) ^ A := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hn : (1 : ℝ) ≤ movingLength T k := by exact_mod_cast (hl k hk hb).2.1
  have hclip : (movingLength T k : ℝ) * (Real.log T) ^ A ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show movingLength T k ≤ movingClip T k from
      min_le_right _ _)) hp).trans (hc k hk hb)
  have h := (hd k hk hb).2
  unfold movingBandDiagonal at h
  have hs : (∑ n ∈ movingBandSet T k, ‖movingBandCoeff T k n‖ ^ 2) ≤
      2 * (4 * Real.exp 2 + 4) * Real.exp (-2 * (k : ℝ)) := by
    apply le_of_mul_le_mul_left _ ht0
    linarith only [h]
  have hbnd := (linearShifts_error ht k).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  push_cast at hbnd
  apply (mul_le_mul_of_nonneg_right hbnd hp).trans
  have hsum : (36 * (movingLength T k : ℝ) + 1) * (Real.log T) ^ A ≤ 37 * T := by
    linarith only [hclip, mul_le_mul_of_nonneg_right hn hp]
  field_simp
  linarith only [hsum]

def MovingLinearShiftUpper (B : ℝ) : Prop :=
  ∃ K U : ℝ, 0 ≤ K ∧ ∀ T : ℝ, U ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      linearShifts T k ≤ K * Real.exp (-2 * (k : ℝ))

theorem moving_tail_of_linearShifts {B : ℝ} (hB : 0 < B) (hh : MovingLinearShiftUpper B) :
    MovingTailUpper B := by
  apply moving_tail_of_shortShifts hB (H := 0)
  obtain ⟨K, U, hK, h⟩ := hh
  obtain ⟨V, hV⟩ := eventually_atTop.mp (linearShifts_log_saving hB 0)
  refine ⟨2 * K + 11840 * (4 * Real.exp 2 + 4), max U V, by positivity, ?_⟩
  intro T ht hd k hk hb
  obtain ⟨hu, hv⟩ := max_le_iff.mp ht
  have hc := hV T hv k hk hb
  rw [Real.rpow_zero, mul_one] at hc
  linarith only [(abs_le.mp hc).2, h T hu hd k hk hb]

end RiemannResearch.Analysis.ConreyBaluyot
