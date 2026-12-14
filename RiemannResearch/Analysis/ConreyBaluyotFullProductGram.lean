/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFreezeShifts
import RiemannResearch.Analysis.ConreyBaluyotLinearShifts
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.ConreyBaluyotShiftDifferences
import RiemannResearch.Analysis.HaarLogWindow

/-!
# The complete centered product on a dyadic interval

Apply the Haar majorant to the whole finite Euler product. A single
backward-shift sum includes both ends of the interval. The diagonal
is exact. Freezing the smaller power and linearizing the logarithm
cost at most 44/T times two local squares per shift. Neither the
mollifier length nor its smoothing scale is tied to the strike.

Source: the signed Haar and CRT decompositions in this project.
-/

noncomputable section
open Complex Filter Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open HaarLogWindow TentFourierIntegral

def logPair (T : ℝ) (c : ℕ → ℂ) (m n : ℕ) : ℝ :=
  (c m * star (c n)).re * kernel (T * (Real.log m - Real.log n))

def logShift (T : ℝ) (c : ℕ → ℂ) (m h : ℕ) : ℝ :=
  if h < m then logPair T c m (m - h) else 0

private theorem logPair_swap (T : ℝ) (c : ℕ → ℂ) (m n : ℕ) :
    logPair T c m n = logPair T c n m := by
  have he : kernel (T * (Real.log m - Real.log n)) =
      kernel (T * (Real.log n - Real.log m)) := by
    rw [show T * (Real.log m - Real.log n) = -(T * (Real.log n - Real.log m)) by ring]
    simp [kernel, tent]
  unfold logPair
  rw [he]
  simp only [Complex.star_def, mul_re, conj_re, conj_im]
  ring

private theorem logPair_row {T : ℝ} (ht : 0 < T) {X J : ℕ} (hx : (X : ℝ) ≤ T * J)
    (c : ℕ → ℂ) {m : ℕ} (hm : m ∈ Finset.Icc 1 X) :
    (∑ n ∈ Finset.Icc 1 X, if n < m then logPair T c m n else 0) =
      ∑ i ∈ Finset.range (2 * J), logShift T c m (i + 1) := by
  have hm' := Finset.mem_Icc.mp hm
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm'.1
  have hb : (m : ℝ) ≤ T * J := (Nat.cast_le.mpr hm'.2).trans hx
  have he : (∑ n ∈ Finset.Icc 1 X, if n < m then logPair T c m n else 0) =
      ∑ n ∈ Finset.Icc 1 X, if n < m ∧ m - n ≤ 2 * J then logPair T c m n else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : m - n ≤ 2 * J
    · simp [h]
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hnm : n ≤ m := by omega
    have hd : (2 : ℝ) * J ≤ m - (n : ℝ) := by
      rw [← Nat.cast_sub hnm]
      exact_mod_cast (le_of_not_ge h)
    have hl := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
    rw [Real.log_div hn0.ne' hm0.ne', le_sub_iff_add_le, le_div_iff₀ hm0] at hl
    have hz : kernel (T * (Real.log m - Real.log n)) = 0 := by
      apply kernel_vanish
      apply le_trans _ (le_abs_self _)
      apply le_of_mul_le_mul_right _ hm0
      linarith only [mul_le_mul_of_nonneg_left hl ht.le,
        mul_le_mul_of_nonneg_left hd ht.le, hb]
    simp [logPair, hz]
  rw [he]
  unfold logShift
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ => m - (i + 1))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro i hi j hj hij
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    refine ⟨m - n - 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i _
    rfl

/-- Exact Gram identity with the positive shifts counted twice. -/
theorem full_product_gram {T : ℝ} (ht : 0 < T) {X J : ℕ} (hx : (X : ℝ) ≤ T * J)
    (c : ℕ → ℂ) :
    gram (Finset.Icc 1 X) c (fun n => -Real.log n) T =
      2 * (∑ m ∈ Finset.Icc 1 X, ‖c m‖ ^ 2) +
      2 * ∑ m ∈ Finset.Icc 1 X, ∑ i ∈ Finset.range (2 * J), logShift T c m (i + 1) := by
  let S := Finset.Icc 1 X
  let F := fun (m n : ℕ) => if n < m then logPair T c m n else 0
  have he : gram S c (fun n => -Real.log n) T =
      ∑ m ∈ S, ∑ n ∈ S, ((if n = m then 2 * ‖c m‖ ^ 2 else 0) + F m n + F n m) := by
    rw [gram, re_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [re_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [show -Real.log m - -Real.log n = Real.log n - Real.log m by ring]
    rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have hc : (c m * star (c n)).re = (c n * star (c m)).re := by
      simp only [Complex.star_def, mul_re, conj_re, conj_im]
      ring
    rcases lt_trichotomy n m with h | h | h
    · simp only [F, if_neg h.ne, if_pos h, if_neg (not_lt.mpr h.le), zero_add, add_zero]
      rw [logPair_swap, logPair, ← hc]
    · subst n
      simp [F, Complex.sq_norm, normSq_apply, Complex.star_def, mul_re]
      <;> ring
    · simp only [F, if_neg h.ne', if_neg (not_lt.mpr h.le), if_pos h, zero_add, logPair]
      rw [← hc]
  have hd : (∑ m ∈ S, ∑ n ∈ S, if n = m then 2 * ‖c m‖ ^ 2 else 0) =
      2 * ∑ m ∈ S, ‖c m‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm => by simp [hm]
  have hr : (∑ m ∈ S, ∑ n ∈ S, F m n) =
      ∑ m ∈ S, ∑ i ∈ Finset.range (2 * J), logShift T c m (i + 1) :=
    Finset.sum_congr rfl fun _ hm => logPair_row ht hx c hm
  rw [he]
  simp only [Finset.sum_add_distrib]
  rw [hd, Finset.sum_comm (f := fun m n => F n m), hr]
  unfold S
  ring

private theorem logShift_error {T σ : ℝ} (ht : 8 ≤ T) (hs : 0 < σ) (hs1 : σ ≤ 1)
    (y : ℝ) (N : ℕ) {m h : ℕ} (hm : 0 < m) (hh : 0 < h) :
    let c := centeredProductCoeff σ y N
    |logShift T c m h - divisorRow T σ y N m h| ≤
      44 / T * (‖c m‖ ^ 2 + ‖c (m - h)‖ ^ 2) := by
  intro c
  have ht0 : 0 < T := by linarith
  by_cases hhm : h < m
  swap
  · have hw : shiftWeight T m h = 0 := by
      by_contra hw
      have := (support_above_one ht hm hh hw).1
      omega
    rw [logShift, if_neg hhm, divisorRow, hw, mul_zero, sub_zero, abs_zero]
    positivity
  let z := (c m * star (c (m - h))).re
  have hz : |z| ≤ ‖c m‖ ^ 2 + ‖c (m - h)‖ ^ 2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_star]
    linarith only [sq_nonneg (‖c m‖ - ‖c (m - h)‖), sq_nonneg ‖c m‖, sq_nonneg ‖c (m - h)‖]
  have ha : |logShift T c m h - z * shiftWeight T m h| ≤ 40 / T * |z| := by
    have hn : 0 < ((m - h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlin := linear_kernel_error (by linarith : 4 ≤ T) hn
      (Nat.cast_le.mpr (Nat.sub_le m h))
    rw [show (m : ℝ) - ((m - h : ℕ) : ℝ) = h by rw [Nat.cast_sub hhm.le,sub_sub_cancel]] at hlin
    rw [logShift, if_pos hhm, logPair]
    change |z * _ - z * _| ≤ _
    rw [← mul_sub, abs_mul, mul_comm |z|]
    exact mul_le_mul_of_nonneg_right hlin (abs_nonneg _)
  have hb : |z * shiftWeight T m h - divisorRow T σ y N m h| ≤ 4 / T * |z| := by
    by_cases hw : shiftWeight T m h = 0
    · rw [hw, divisorRow, hw, mul_zero, mul_zero, sub_zero, abs_zero]
      positivity
    obtain ⟨hn, hmul, _⟩ := support_above_one ht hm hh hw
    let q := ((↑(m - h) : ℝ) / m) ^ σ
    have hr := frozen_ratio ht hs hs1 (by omega : 0 < m - h) hmul
    rw [divisorRow_eq hn]
    change |z * shiftWeight T m h - z * shiftWeight T m h * q| ≤ _
    rw [show z * shiftWeight T m h - z * shiftWeight T m h * q =
      (1 - q) * shiftWeight T m h * z by ring, abs_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hr.1), show (4 : ℝ) / T = 2 / T * 2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hr.2 (abs_kernel_le _)
      (abs_nonneg _) (by positivity)) (abs_nonneg _)
  apply (abs_sub_le _ (z * shiftWeight T m h) _).trans
  apply (add_le_add ha hb).trans
  rw [← add_mul, show 40 / T + 4 / T = 44 / T by ring]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

/-- The only shift loss is proportional to the length divided by the height. -/
theorem full_shift_error {T σ y : ℝ} (ht : 8 ≤ T) (hs : 1 / 2 < σ) (hs1 : σ ≤ 1)
    (hy : 0 < y) {N : ℕ} (hn : 1 ≤ N) (J X : ℕ) :
    |(∑ m ∈ Finset.Icc 1 X, ∑ i ∈ Finset.range (2 * J),
      logShift T (centeredProductCoeff σ y N) m (i + 1)) - divisorShifts T σ y N J X| ≤
      176 * (J : ℝ) / T * (firstPoleFactor σ y N - 1) := by
  have ht0 : 0 < T := by linarith
  rw [divisorShifts, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  trans ∑ _i ∈ Finset.range (2 * J), 44 / T * (2 * (firstPoleFactor σ y N - 1))
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply le_trans _ (mul_le_mul_of_nonneg_left (fixed_shift_budget hs hy hn X (i + 1))
      (by positivity : 0 ≤ 44 / T))
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun m hm => logShift_error ht (by linarith) hs1 y N
      (Finset.mem_Icc.mp hm).1 (Nat.succ_pos i)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

/-- Upper bound with the original signed CRT sum, for arbitrary admissible
scale and strike. -/
theorem productHead_haar {T σ y : ℝ} (ht : 8 ≤ T) (hs : 1 / 2 < σ) (hs1 : σ ≤ 1)
    (hy : 0 < y) {N J X : ℕ} (hn : 1 ≤ N) (hx : (X : ℝ) ≤ T * J) :
    (∫ t in T / 2..T, ‖productHead σ y N X t‖ ^ 2) ≤
      128 * Real.pi * T * (2 * (firstPoleFactor σ y N - 1) +
        2 * (divisorShifts T σ y N J X + 176 * (J : ℝ) / T * (firstPoleFactor σ y N - 1))) := by
  have ht0 : 0 < T := by linarith
  have h := block_le_gram (Finset.Icc 1 X) (centeredProductCoeff σ y N) (fun n => -Real.log n) ht0
  rw [full_product_gram ht0 hx] at h
  simp only [polynomial, ofReal_neg] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := centeredProductCoeff_hasSum hs hy hn
  have hd := (hc.summable.sum_le_tsum (Finset.Icc 1 X) (fun _ _ => sq_nonneg _)).trans_eq hc.tsum_eq
  have he := (abs_le.mp (full_shift_error ht hs hs1 hy hn J X)).2
  linarith only [hd, he]

end RiemannResearch.Analysis.ConreyBaluyot
