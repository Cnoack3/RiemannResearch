/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotWeightedBox
import RiemannResearch.Analysis.ConreyBaluyotWeightedResidue
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import RiemannResearch.Analysis.ConreyBaluyotReducedProducts
import RiemannResearch.Analysis.HaarLogWindow
import Mathlib.Tactic.GCongr

/-!
# Only logarithmically many shift scales in the absolute CRT estimate

Stop the short sum at T⌈log⁴ T⌉. Its inner shift sum ends at twice
that depth by support. Both Lambert masses are still available here.
Use the weighted rectangular estimate on the complementary interval.
The full cost is O(T^(-2σ) y² (2σ−1)² (1+log log T)).

Source: direct summation of the imported finite kernel estimates.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate HaarLogWindow

theorem residueError_short {T : ℝ} (ht : 0 < T) (s : ℝ) (J d e : ℕ) {H X : ℕ}
    (hx : (X : ℝ) ≤ T * H) :
    residueError T s J X d e = residueError T s (min J H) X d e := by
  unfold residueError
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  symm
  apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl
    (Nat.mul_le_mul_left 2 (min_le_left J H)))
  intro j hj hn
  have h : 2 * H < j := by
    simp only [Finset.mem_Icc] at hj hn
    omega
  have hr0 : 0 < r := (Finset.mem_Icc.mp hr).1
  have hr1 : (r : ℝ) ≤ T * H :=
    (Nat.cast_le.mpr ((Finset.mem_Icc.mp hr).2.trans (Nat.div_le_self _ _))).trans hx
  have hj1 : 2 * (H : ℝ) ≤ j := by exact_mod_cast h.le
  have hz : shiftWeight T r j = 0 := by
    apply kernel_vanish
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ (by positivity)]
    linarith only [hr1, mul_le_mul_of_nonneg_left hj1 ht.le]
  rw [classWeight, hz, mul_zero, mul_zero]

theorem residueRows_short {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    (hy : 0 < y) (hw : 1 / 2 ≤ (weight σ y).re) (N J : ℕ) {H X : ℕ}
    (hx : (X : ℝ) ≤ T * H) :
    |residueRows T σ y N J X| ≤
      6144 * T ^ (-(2 * σ)) * y ^ 2 * (2 * σ - 1) ^ 2 * reciprocalMass (2 * H) := by
  have hd : 0 < 2 * σ - 1 := by linarith
  have hr := reciprocalMass_nonneg (2 * H)
  have hm : rowPowerHead (2 * σ) (2 * min J H) ≤ reciprocalMass (2 * H) := by
    apply (rowPowerHead_le_harmonic (by linarith) _).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl
      (Nat.mul_le_mul_left 2 (min_le_right J H))) (by intros; positivity)
  let A := ∑ d ∈ Finset.Icc 1 N, |mellinRealCoeff σ y d|
  have ha : A ≤ 16 * y * (2 * σ - 1) := by
    simpa only [A, mul_one, Nat.cast_one, div_one] using
      mellin_multiples_mass hs hy hw (show 0 < (1 : ℕ) by decide) N
  have ha0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  trans A * A * (24 * T ^ (-(2 * σ)) * reciprocalMass (2 * H))
  · unfold residueRows A
    rw [Finset.sum_mul, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro d hd'
    rw [Finset.mul_sum, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e he
    have hdp := (Finset.mem_Icc.mp hd').1
    have hep := (Finset.mem_Icc.mp he).1
    rw [abs_mul, abs_mul, residueError_short ht _ _ _ _ hx]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (residueError_le ht (by linarith) (by linarith) hdp hep _ _).trans
    have h1 : (1 : ℝ) ≤ Nat.gcd d e := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left _ hdp)
    have h0 := rowPowerHead_nonneg (2 * σ) (2 * min J H)
    apply (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))).trans
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul ha ha ha0 (by positivity))
      (by positivity : 0 ≤ 24 * T ^ (-(2 * σ)) * reciprocalMass (2 * H))).trans_eq
    ring

private theorem short_log {L : ℝ} (hl : 1 ≤ L) :
    reciprocalMass (2 * ⌈L ^ 4⌉₊) ≤ 4 * (1 + Real.log L) := by
  have hl0 := zero_lt_one.trans_le hl
  have hc : 1 ≤ (⌈L ^ 4⌉₊ : ℝ) := (one_le_pow₀ hl).trans (Nat.le_ceil _)
  have hh : 0 < (⌈L ^ 4⌉₊ : ℝ) := zero_lt_one.trans_le hc
  have hs : 2 * (⌈L ^ 4⌉₊ : ℝ) ≤ 4 * L ^ 4 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ 4),
      show 1 ≤ L ^ 4 from one_le_pow₀ hl]
  apply (reciprocalMass_le _).trans
  push_cast
  have h := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity), Real.log_pow] at h
  push_cast at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private theorem short_tail {T σ y : ℝ} (ht : 0 < T) (hl : 1 ≤ Real.log T)
    (hs : 1 / 2 < σ) (hd : 1 ≤ (2 * σ - 1) * Real.log T) (hy : 0 < y)
    {N : ℕ} (hn : 1 ≤ N) (hnt : (N : ℝ) ≤ T)
    (hc : (N : ℝ) ≤ 11 * y * Real.log T) {H : ℕ} (hh : Real.log T ^ 4 ≤ (H : ℝ)) :
    (T * H) ^ (-(2 * σ)) * N * y * (2 * σ - 1) * reciprocalMass N ^ 2 ≤
      44 * T ^ (-(2 * σ)) * y ^ 2 * (2 * σ - 1) ^ 2 := by
  have hl0 := zero_lt_one.trans_le hl
  have hh1 : (1 : ℝ) ≤ H := (one_le_pow₀ hl).trans hh
  have hh0 := zero_lt_one.trans_le hh1
  have hδ : 0 < 2 * σ - 1 := by linarith
  have hr := reciprocalMass_nonneg N
  have hm : reciprocalMass N ≤ 2 * Real.log T := by
    linarith only [reciprocalMass_le N, Real.log_le_log (Nat.cast_pos.mpr hn) hnt, hl]
  have he : (H : ℝ) ^ (-(2 * σ)) ≤ 1 / Real.log T ^ 4 := by
    apply (Real.rpow_le_rpow_of_exponent_le hh1 (by linarith : -(2 * σ) ≤ -1)).trans
    rw [Real.rpow_neg hh0.le (1 : ℝ), Real.rpow_one, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hh
  rw [Real.mul_rpow ht.le hh0.le]
  calc
    _ ≤ T ^ (-(2 * σ)) * (1 / Real.log T ^ 4) * (11 * y * Real.log T) * y *
        (2 * σ - 1) * (2 * Real.log T) ^ 2 := by gcongr
    _ = 44 * T ^ (-(2 * σ)) * y ^ 2 * (2 * σ - 1) * (1 / Real.log T) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [sq (2 * σ - 1), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hl0).mpr hd) (by positivity)

theorem residueRows_loglog {T σ y : ℝ} (ht : 0 < T) (hl : 1 ≤ Real.log T)
    (hs : 1 / 2 < σ) (hs' : σ ≤ 1) (hd : 1 ≤ (2 * σ - 1) * Real.log T)
    (hy : 0 < y) (hw : 1 / 2 ≤ (weight σ y).re) {N : ℕ} (hn : 1 ≤ N)
    (hnt : (N : ℝ) ≤ T) (hc : (N : ℝ) ≤ 11 * y * Real.log T)
    {X : ℕ} (hx : (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ)) :
    |residueRows T σ y N (9 * N) X| ≤
      1418496 * T ^ (-(2 * σ)) * y ^ 2 * (2 * σ - 1) ^ 2 * (1 + Real.log (Real.log T)) := by
  let H := ⌈Real.log T ^ 4⌉₊
  let M := min X ⌊T * H⌋₊
  let A := T ^ (-(2 * σ)) * y ^ 2 * (2 * σ - 1) ^ 2
  have ha : 0 ≤ A := by unfold A; positivity
  have hh : Real.log T ^ 4 ≤ (H : ℝ) := Nat.le_ceil _
  have hh1 : 1 ≤ H := Nat.one_le_cast.mp ((one_le_pow₀ hl).trans hh)
  have hm : (M : ℝ) ≤ T * H :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have h1 : |residueRows T σ y N (9 * N) M| ≤ 24576 * A * (1 + Real.log (Real.log T)) := by
    apply (residueRows_short ht hs hs' hy hw N (9*N) hm).trans
    have h : reciprocalMass (2 * H) ≤ 4 * (1 + Real.log (Real.log T)) := short_log hl
    have b := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6144 * A)
    unfold A at *
    linarith only [b]
  have h2 : |residueRows T σ y N (9*N) X - residueRows T σ y N (9*N) M| ≤ 1393920 * A := by
    unfold M
    rcases le_total ⌊T * H⌋₊ X with he|he
    · rw [min_eq_right he]
      apply (residueRows_weighted_box ht hs hy hw N hh1 he hx).trans
      have h := mul_le_mul_of_nonneg_left (short_tail ht hl hs hd hy hn hnt hc hh)
        (by norm_num : (0 : ℝ) ≤ 31680)
      unfold A
      linarith only [h]
    · rw [min_eq_left he, sub_self, abs_zero]
      positivity
  have h3 := mul_nonneg ha (Real.log_nonneg hl)
  have h4 := abs_le.mp h1
  have h5 := abs_le.mp h2
  unfold A at *
  rw [abs_le]
  constructor <;> linarith only [h3, h4.1, h4.2, h5.1, h5.2]

#print axioms residueRows_loglog

end RiemannResearch.Analysis.ConreyBaluyot
