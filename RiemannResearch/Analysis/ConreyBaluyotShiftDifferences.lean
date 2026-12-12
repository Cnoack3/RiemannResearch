/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotLinearShifts
import RiemannResearch.Analysis.HaarLogWindow

/-!
# Pairing the dilated shifts and removing the constant row

Fix the larger product index m, and extend the finite band by zero.
The weight of the backward shift h is 4(1-Th/m)₊ - (2-Th/m)₊.
Pairing shifts 2j-1 and 2j proves that the sum over all positive
shifts lies in [-2,0]. Thus the locally constant coefficient costs
nothing in the upper bound. The signed difference is all that remains.
-/

noncomputable section
open Complex Filter Set
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open HaarLogWindow TentFourierIntegral

def shiftWeight (T : ℝ) (m h : ℕ) : ℝ := kernel (T * h / m)

private theorem tent_mono_positive {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    tent 1 b ≤ tent 1 a := by
  unfold tent
  rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
  exact max_le_max (sub_le_sub_left hab _) le_rfl

private theorem paired_tent_bounds {T : ℝ} (ht : 0 < T) (m J : ℕ) :
    let v := fun i : ℕ => tent 1 (T * i / m)
    let w := fun i : ℕ => tent 2 (T * i / m)
    4 * (∑ i ∈ Finset.range J, v (i + 1)) ≤ ∑ i ∈ Finset.range (2 * J), w (i + 1) ∧
    (∑ i ∈ Finset.range (2 * J), w (i + 1)) ≤
      4 * (∑ i ∈ Finset.range J, v (i + 1)) + 2 * (1 - v J) := by
  let v := fun i : ℕ => tent 1 (T * i / m)
  let w := fun i : ℕ => tent 2 (T * i / m)
  have hs (x : ℝ) : tent 2 (2 * x) = 2 * tent 1 x := by
    unfold tent
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero, mul_sub, mul_one]
  change 4 * (∑ i ∈ Finset.range J, v (i + 1)) ≤ ∑ i ∈ Finset.range (2 * J), w (i + 1) ∧
    (∑ i ∈ Finset.range (2 * J), w (i + 1)) ≤
      4 * (∑ i ∈ Finset.range J, v (i + 1)) + 2 * (1 - v J)
  induction J with
  | zero => norm_num [v, tent]
  | succ j ih =>
    have h1 : w (2 * j + 1) = 2 * tent 1 (T * (j + 1 / 2 : ℝ) / m) := by
      unfold w
      push_cast
      rw [show T * (2 * (j : ℝ) + 1) / m = 2 * (T * (j + 1 / 2 : ℝ) / m) by ring, hs]
    have h2 : w (2 * j + 1 + 1) = 2 * v (j + 1) := by
      unfold w v
      push_cast
      rw [show T * (2 * (j : ℝ) + 1 + 1) / m = 2 * (T * (j + 1 : ℝ) / m) by ring, hs]
    have hl : 2 * v (j + 1) ≤ w (2 * j + 1) := by
      rw [h1]
      unfold v
      push_cast
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply tent_mono_positive (by positivity)
      gcongr
      norm_num
    have hu : w (2 * j + 1) ≤ 2 * v j := by
      rw [h1]
      unfold v
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply tent_mono_positive (by positivity)
      gcongr
      norm_num
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    simp only [Finset.sum_range_succ]
    constructor <;> linarith only [ih.1, ih.2, hl, hu, h2]

/-- The total signed weight of a full row. Both inequalities are uniform
even when m/T is not integral. -/
theorem shiftWeight_sum {T : ℝ} (ht : 0 < T) {m J : ℕ} (hm : 0 < m)
    (hJ : (m : ℝ) ≤ T * J) :
    -2 ≤ ∑ i ∈ Finset.range (2 * J), shiftWeight T m (i + 1) ∧
      (∑ i ∈ Finset.range (2 * J), shiftWeight T m (i + 1)) ≤ 0 := by
  let v := fun i : ℕ => tent 1 (T * i / m)
  let w := fun i : ℕ => tent 2 (T * i / m)
  have hz (i : ℕ) (hi : J ≤ i) : v i = 0 := by
    apply tent_eq_zero_of_le_abs
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ (by positivity : 0 < (m : ℝ)), one_mul]
    exact hJ.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) ht.le)
  have he : (∑ i ∈ Finset.range (2 * J), v (i + 1)) = ∑ i ∈ Finset.range J, v (i + 1) := by
    rw [two_mul, Finset.sum_range_add]
    have h0 : (∑ i ∈ Finset.range J, v (J + i + 1)) = 0 :=
      Finset.sum_eq_zero (fun i _ => hz _ (by omega))
    rw [h0, add_zero]
  obtain ⟨hl, hu⟩ := paired_tent_bounds ht m J
  change 4 * (∑ i ∈ Finset.range J, v (i + 1)) ≤ ∑ i ∈ Finset.range (2 * J), w (i + 1) at hl
  change (∑ i ∈ Finset.range (2 * J), w (i + 1)) ≤
      4 * (∑ i ∈ Finset.range J, v (i + 1)) + 2 * (1 - v J) at hu
  rw [hz J le_rfl] at hu
  change -2 ≤ ∑ i ∈ Finset.range (2 * J), (4 * v (i + 1) - w (i + 1)) ∧
    (∑ i ∈ Finset.range (2 * J), (4 * v (i + 1) - w (i + 1))) ≤ 0
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, he]
  constructor <;> linarith only [hl, hu]

def paddedBandCoeff (T : ℝ) (k n : ℕ) : ℂ :=
  if n ∈ movingBandSet T k then movingBandCoeff T k n else 0

def shiftProduct (T : ℝ) (k m h : ℕ) : ℝ :=
  (movingBandCoeff T k m * star (paddedBandCoeff T k (m - h))).re

theorem linearEntry_sum (T : ℝ) (k m : ℕ) :
    (∑ n ∈ movingBandSet T k, linearEntry T k m n) =
      ∑ i ∈ Finset.range (18 * movingLength T k),
        shiftProduct T k m (i + 1) * shiftWeight T m (i + 1) := by
  let S := movingBandSet T k
  let J := 18 * movingLength T k
  let f := fun n : ℕ => (movingBandCoeff T k m * star (movingBandCoeff T k n)).re *
    kernel (T * ((m : ℝ) - n) / m)
  have he : (∑ i ∈ Finset.range J, shiftProduct T k m (i + 1) * shiftWeight T m (i + 1)) =
      ∑ i ∈ Finset.range J, if m - (i + 1) ∈ S then f (m - (i + 1)) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : m - (i + 1) ∈ S
    · have hn : 0 < m - (i + 1) :=
        lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hi).1
      rw [if_pos hi, shiftProduct, paddedBandCoeff, if_pos hi, shiftWeight]
      dsimp only [f]
      rw [Nat.cast_sub (by omega : i + 1 ≤ m), sub_sub_cancel]
    · simp only [if_neg hi, shiftProduct, paddedBandCoeff, show movingBandSet T k = S by rfl,
        star_zero, mul_zero, zero_re, zero_mul]
  rw [he, ← Finset.sum_filter]
  unfold linearEntry
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ => m - (i + 1))
  · intro i hi
    obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hi
    have hn : 0 < m - (i + 1) :=
      lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hs).1
    have hi' := Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨hs, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : i + 1 ≤ m), sub_right_comm, sub_self, zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (show i + 1 ≤ J from hi')
  · intro i hi j hj hij
    have hi' : 0 < m - (i + 1) :=
      lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).2).1
    have hj' : 0 < m - (j + 1) :=
      lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).2).1
    omega
  · intro n hn
    obtain ⟨hn, hnm, h⟩ := Finset.mem_filter.mp hn
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm.le)),
      ← Nat.cast_sub hnm.le, Nat.cast_le] at h
    change m - n ≤ J at h
    have heq : m - (m - n - 1 + 1) = n := by omega
    exact ⟨m - n - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), heq.symm ▸ hn⟩, heq⟩
  · intro i _
    rfl

/-- A signed sum of backward differences of the actual weighted divisor
coefficients. The lower boundary is included by extension by zero. -/
def shiftDifferences (T : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ movingBandSet T k, ∑ i ∈ Finset.range (18 * movingLength T k),
    (movingBandCoeff T k m * star (paddedBandCoeff T k (m - (i + 1)) -
      movingBandCoeff T k m)).re * shiftWeight T m (i + 1)

def shiftConstant (T : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ movingBandSet T k, ‖movingBandCoeff T k m‖ ^ 2 *
    ∑ i ∈ Finset.range (18 * movingLength T k), shiftWeight T m (i + 1)

theorem linearShifts_split (T : ℝ) (k : ℕ) :
    linearShifts T k = shiftDifferences T k + shiftConstant T k := by
  unfold linearShifts shiftDifferences shiftConstant
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [linearEntry_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [shiftProduct, star_sub, mul_sub, Complex.sub_re, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  ring

theorem shiftConstant_bounds {T : ℝ} (ht : 2 ≤ T) (k : ℕ) :
    -2 * (∑ n ∈ movingBandSet T k, ‖movingBandCoeff T k n‖ ^ 2) ≤ shiftConstant T k ∧
      shiftConstant T k ≤ 0 := by
  have ht0 : 0 < T := by linarith
  have ha (m : ℕ) (hm : m ∈ movingBandSet T k) :
      -2 ≤ ∑ i ∈ Finset.range (18 * movingLength T k), shiftWeight T m (i + 1) ∧
      (∑ i ∈ Finset.range (18 * movingLength T k), shiftWeight T m (i + 1)) ≤ 0 := by
    have hm0 := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1
    have hu := (Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ioc.mp hm).2
    rw [eulerProductCut, Nat.cast_mul] at hu
    have hc : (⌈8 * T⌉₊ : ℝ) ≤ 9 * T :=
      by linarith only [ht, Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * T)]
    have hl : (m : ℝ) ≤ T * ((9 * movingLength T k : ℕ) : ℝ) := by
      push_cast
      linarith only [hu, mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (movingLength T k))]
    simpa only [← Nat.mul_assoc, show (2 : ℕ) * 9 = 18 by norm_num] using
      shiftWeight_sum ht0 hm0 hl
  unfold shiftConstant
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    rw [mul_comm (-2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (ha m hm).1 (sq_nonneg _)
  · exact Finset.sum_nonpos fun m hm =>
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (ha m hm).2

/-- A quantitative estimate on the actual analytic tail, with no
hypothesis on the size or sign of the arithmetic difference sum. -/
theorem movingTailEnergy_le_differences {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingTailEnergy T k ≤ 512 * Real.pi * T * shiftDifferences T k +
        (256 * Real.pi * 11844 * (4 * Real.exp 2 + 4) + 2704) * T * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), movingBand_comparison hB (le_refl (0 : ℝ)),
    bandNear_bound hB, linearShifts_log_saving hB 0] with T ht hc hn he
  intro k hk hb
  have ht0 : 0 < T := by linarith
  have hc' := (hc k hk hb).1
  rw [Real.rpow_zero] at hc'
  have he' := he k hk hb
  rw [Real.rpow_zero, mul_one, linearShifts_split] at he'
  have hn' := (abs_le.mp (hn k hk hb 0)).2
  rw [Nat.cast_zero] at hn'
  have hl : bandNear T k 0 + bandShifts T k 0 ≤
      2 * shiftDifferences T k + 11844 * (4 * Real.exp 2 + 4) * Real.exp (-2 * (k : ℝ)) := by
    linarith only [hn', (abs_le.mp he').2, (shiftConstant_bounds ht k).2]
  have hg := (movingBandEnergy_le_shifts ht k 0).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))
  linarith only [hc', hg]

/-- The direct signed upper estimate on differences. -/
def MovingDifferenceUpper (B : ℝ) : Prop :=
  ∃ K U : ℝ, 0 ≤ K ∧ ∀ T : ℝ, U ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      shiftDifferences T k ≤ K * Real.exp (-2 * (k : ℝ))

theorem moving_linearShifts_iff_differences {B : ℝ} (hB : 0 < B) :
    MovingLinearShiftUpper B ↔ MovingDifferenceUpper B := by
  constructor
  · rintro ⟨K, U, hK, hh⟩
    obtain ⟨V, hV⟩ := eventually_atTop.mp (movingBandDiagonal_bound hB)
    refine ⟨K + 4 * (4 * Real.exp 2 + 4), max U (max V 2), by positivity, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hu, hv, ht2⟩ := (max_le_iff.mp ht).imp id max_le_iff.mp
    have ht0 : 0 < T := by linarith
    have h := (hV T hv k hk hb).2
    unfold movingBandDiagonal at h
    have hs : (∑ n ∈ movingBandSet T k, ‖movingBandCoeff T k n‖ ^ 2) ≤
        2 * (4 * Real.exp 2 + 4) * Real.exp (-2 * (k : ℝ)) := by
      apply le_of_mul_le_mul_left _ ht0
      linarith only [h]
    linarith only [hs, (shiftConstant_bounds ht2 k).1, linearShifts_split T k, hh T hu hd k hk hb]
  · rintro ⟨K, U, hK, hh⟩
    refine ⟨K, max U 2, hK, ?_⟩
    intro T ht hd k hk hb
    obtain ⟨hu, ht2⟩ := max_le_iff.mp ht
    rw [linearShifts_split]
    exact (add_le_of_nonpos_right (shiftConstant_bounds ht2 k).2).trans (hh T hu hd k hk hb)

theorem moving_tail_of_differences {B : ℝ} (hB : 0 < B) (hh : MovingDifferenceUpper B) :
    MovingTailUpper B :=
  moving_tail_of_linearShifts hB ((moving_linearShifts_iff_differences hB).mpr hh)

theorem moving_energy_three_sevenths_of_differences (hh : MovingDifferenceUpper (3 / 7)) :
    MovingEnergyUpper (3 / 7) :=
  (moving_energy_iff_tail (by norm_num : (0 : ℝ) < 3 / 7)).mpr
    (moving_tail_of_differences (by norm_num) hh)

end RiemannResearch.Analysis.ConreyBaluyot
