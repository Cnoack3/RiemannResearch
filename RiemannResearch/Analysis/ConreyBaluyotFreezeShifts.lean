/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotPrincipalBound
import RiemannResearch.Analysis.ConreyBaluyotShiftDifferences
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.HaarLogWindow

/-!
# Removing the inner power and the two lower cutoffs

The support of the paired weight forces h/m < 2/T. Freezing the
factor (m-h)^(-σ) at m^(-σ) therefore costs O(1/T) times a product
of centered coefficients. When one index is below the band, only
the first four shifts can contribute. No absolute values are placed
inside the divisor sums when bounding these errors.
-/

noncomputable section
open Complex Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open HaarLogWindow

def divisorRow (T σ y : ℝ) (N m h : ℕ) : ℝ :=
  productDivisorCoeff σ y N m * productDivisorCoeff σ y N (m - h) *
    (m : ℝ) ^ (-(2 * σ)) * shiftWeight T m h

def divisorShifts (T σ y : ℝ) (N J X : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 X, ∑ i ∈ Finset.range (2 * J), divisorRow T σ y N m (i + 1)

private theorem support_above_one {T : ℝ} (ht : 8 ≤ T) {m h : ℕ} (hm : 0 < m) (hh : 0 < h)
    (hw : shiftWeight T m h ≠ 0) :
    1 < m - h ∧ (h : ℝ) * T < 2 * m ∧ (4 < h → T < ((m - h : ℕ) : ℝ)) := by
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hc : (h : ℝ) * T < 2 * m := by
    by_contra! hc
    apply hw
    apply kernel_vanish
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ hm0]
    linarith only [hc]
  have he : (h : ℝ) + 1 < m := by
    linarith only [hc, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg h), hh1]
  have he' : h + 1 < m := by exact_mod_cast he
  refine ⟨by omega, hc, ?_⟩
  intro h4
  have h4' : (4 : ℝ) < h := by exact_mod_cast h4
  rw [Nat.cast_sub (by omega : h ≤ m)]
  linarith only [hc, mul_lt_mul_of_pos_right h4' (by linarith : 0 < T),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg h), hh1]

private theorem frozen_power {σ : ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) * ((n : ℝ) / m) ^ σ =
      (m : ℝ) ^ (-(2 * σ)) := by
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.div_rpow hn0.le hm0.le, show -(2 * σ) = -σ + -σ by ring,
    Real.rpow_add hm0, Real.rpow_neg hn0.le, Real.rpow_neg hm0.le]
  have hn' : 0 < (n : ℝ) ^ σ := by positivity
  field_simp

private theorem frozen_ratio {T σ : ℝ} (ht : 8 ≤ T) (hs : 0 < σ) (hs1 : σ ≤ 1)
    {m h : ℕ} (hn : 0 < m - h) (hw : (h : ℝ) * T < 2 * m) :
    ((↑(m - h) : ℝ) / m) ^ σ ≤ 1 ∧
      1 - ((↑(m - h) : ℝ) / m) ^ σ ≤ 2 / T := by
  have ht0 : 0 < T := by linarith
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : ((↑(m - h) : ℝ) / m) ≤ 1 :=
    (div_le_one hm0).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hpos : 0 < (↑(m - h) : ℝ) / m := div_pos (Nat.cast_pos.mpr hn) hm0
  have hl := Real.rpow_le_rpow_of_exponent_ge hpos hx hs1
  rw [Real.rpow_one] at hl
  refine ⟨Real.rpow_le_one hpos.le hx hs.le, (sub_le_sub_left hl 1).trans ?_⟩
  rw [Nat.cast_sub (by omega : h ≤ m), show 1 - ((m : ℝ) - h) / m = (h : ℝ) / m by field_simp; ring,
    div_le_div_iff₀ hm0 ht0]
  exact hw.le

def shiftBudget (T : ℝ) (h : ℕ) : ℝ := 4 / T + (if h ≤ 4 then 2 else 0)

private def restrictedShift (T : ℝ) (k m h : ℕ) : ℝ :=
  if T < ((m - h : ℕ) : ℝ) then shiftProduct T k m h * shiftWeight T m h else 0

private theorem restrictedShift_sum {T : ℝ} (ht : 8 ≤ T) (k : ℕ) :
    linearShifts T k =
      ∑ m ∈ Finset.Icc 1 (eulerProductCut T (movingLength T k)),
        ∑ i ∈ Finset.range (18 * movingLength T k), restrictedShift T k m (i + 1) := by
  let X := eulerProductCut T (movingLength T k)
  have he : movingBandSet T k = (Finset.Icc 1 X).filter (fun m : ℕ => T < (m : ℝ)) := by
    ext m
    rw [movingBandSet, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc,
      Nat.floor_lt (by linarith : 0 ≤ T)]
    constructor
    · exact fun h => ⟨⟨Nat.cast_pos.mp (by linarith only [ht, h.1] : 0 < (m : ℝ)), h.2⟩, h.1⟩
    · exact fun h => ⟨h.2, h.1.2⟩
  rw [linearShifts, he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← he, linearEntry_sum]
  by_cases ha : T < (m : ℝ)
  · rw [if_pos ha]
    apply Finset.sum_congr rfl
    intro i _
    rw [restrictedShift]
    split_ifs with hi
    · rfl
    have hn : m - (i + 1) ∉ movingBandSet T k := by
      rw [he, Finset.mem_filter]
      exact fun h => hi h.2
    simp [shiftProduct, paddedBandCoeff, hn]
  · rw [if_neg ha]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h => ha (lt_of_lt_of_le h (Nat.cast_le.mpr (Nat.sub_le m (i + 1)))))

private theorem divisorRow_eq {T : ℝ} {k m h : ℕ} (hn : 1 < m - h) :
    divisorRow T (movingSigma T k) (movingScale T k) (movingLength T k) m h =
      (movingBandCoeff T k m * star (movingBandCoeff T k (m - h))).re *
        shiftWeight T m h * ((↑(m - h) : ℝ) / m) ^ movingSigma T k := by
  have hm1 : m ≠ 1 := by omega
  have he := frozen_power (σ := movingSigma T k) (by omega : 0 < m) (by omega : 0 < m - h)
  rw [divisorRow, ← he]
  simp only [movingBandCoeff, centeredProductCoeff, if_neg hm1, if_neg hn.ne',
    Complex.star_def, conj_ofReal, ← ofReal_mul, ofReal_re]
  ring

theorem shiftBudget_estimate {T : ℝ} (ht : 8 ≤ T) {k : ℕ}
    (hs : 0 < movingSigma T k) (hs1 : movingSigma T k ≤ 1) {m h : ℕ}
    (hm : 0 < m) (hx : m ≤ eulerProductCut T (movingLength T k)) (hh : 0 < h) :
    |restrictedShift T k m h -
      divisorRow T (movingSigma T k) (movingScale T k) (movingLength T k) m h| ≤
      shiftBudget T h * (‖movingBandCoeff T k m‖ ^ 2 + ‖movingBandCoeff T k (m - h)‖ ^ 2) := by
  have ht0 : 0 < T := by linarith
  have hc : 0 ≤ shiftBudget T h := by unfold shiftBudget; split <;> positivity
  by_cases hw : shiftWeight T m h = 0
  · have he : restrictedShift T k m h = 0 := by simp [restrictedShift, hw]
    rw [he, divisorRow, hw, mul_zero, sub_zero, abs_zero]
    positivity
  obtain ⟨hn, hmul, hlow⟩ := support_above_one ht hm hh hw
  have hn' : 0 < m - h := by omega
  have hr := frozen_ratio ht hs hs1 hn' hmul
  let z := (movingBandCoeff T k m * star (movingBandCoeff T k (m - h))).re
  let q := ((↑(m - h) : ℝ) / m) ^ movingSigma T k
  have hz : |z| ≤ ‖movingBandCoeff T k m‖ ^ 2 + ‖movingBandCoeff T k (m - h)‖ ^ 2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_star]
    linarith only [sq_nonneg (‖movingBandCoeff T k m‖ - ‖movingBandCoeff T k (m - h)‖),
      sq_nonneg ‖movingBandCoeff T k m‖, sq_nonneg ‖movingBandCoeff T k (m - h)‖]
  apply le_trans _ (mul_le_mul_of_nonneg_left hz hc)
  rw [divisorRow_eq hn, restrictedShift]
  have hk : |shiftWeight T m h| ≤ 2 := abs_kernel_le _
  by_cases hi : T < ((m - h : ℕ) : ℝ)
  · have hmem : m - h ∈ movingBandSet T k :=
      Finset.mem_Ioc.mpr ⟨(Nat.floor_lt ht0.le).mpr hi, (Nat.sub_le _ _).trans hx⟩
    rw [if_pos hi, shiftProduct, paddedBandCoeff, if_pos hmem]
    change |z * shiftWeight T m h - z * shiftWeight T m h * q| ≤ _
    rw [show z * shiftWeight T m h - z * shiftWeight T m h * q =
      (1 - q) * shiftWeight T m h * z by ring, abs_mul, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hr.1)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (mul_le_mul hr.2 hk (abs_nonneg _) (by positivity)).trans
    unfold shiftBudget
    rw [show 2 / T * 2 = 4 / T by ring]
    split <;> linarith
  · have hh4 : h ≤ 4 := le_of_not_gt (fun h4 => hi (hlow h4))
    rw [if_neg hi, zero_sub, abs_neg]
    change |z * shiftWeight T m h * q| ≤ _
    rw [show z * shiftWeight T m h * q = q * shiftWeight T m h * z by ring, abs_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ q by unfold q; positivity)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (mul_le_mul hr.1 hk (abs_nonneg _) zero_le_one).trans
    rw [shiftBudget, if_pos hh4, one_mul]
    exact le_add_of_nonneg_left (by positivity)

private theorem fixed_shift_budget {T : ℝ} {k : ℕ} (hs : 1 / 2 < movingSigma T k)
    (hy : 0 < movingScale T k) (hn : 1 ≤ movingLength T k) (X h : ℕ) :
    (∑ m ∈ Finset.Icc 1 X, (‖movingBandCoeff T k m‖ ^ 2 +
      ‖movingBandCoeff T k (m - h)‖ ^ 2)) ≤
      2 * (firstPoleFactor (movingSigma T k) (movingScale T k) (movingLength T k) - 1) := by
  let f := fun m => ‖movingBandCoeff T k m‖ ^ 2
  let S := Finset.Icc 1 X
  let A := S.filter (fun m => h < m)
  have h0 : f 0 = 0 := by
    simp [f, movingBandCoeff, centeredProductCoeff,
      Real.zero_rpow (by linarith : -movingSigma T k ≠ 0)]
  have hz := centeredProductCoeff_hasSum hs hy hn
  have hb (U : Finset ℕ) : (∑ n ∈ U, f n) ≤
      firstPoleFactor (movingSigma T k) (movingScale T k) (movingLength T k) - 1 :=
    (hz.summable.sum_le_tsum U (fun _ _ => sq_nonneg _)).trans_eq hz.tsum_eq
  have he : (∑ m ∈ S, f (m - h)) = ∑ m ∈ A.image (fun m => m - h), f m := by
    rw [Finset.sum_image]
    · unfold A
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : h < m
      · rw [if_pos hm]
      · rw [if_neg hm, Nat.sub_eq_zero_of_le (not_lt.mp hm), h0]
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp at hij
      omega
  rw [Finset.sum_add_distrib, two_mul]
  exact add_le_add (hb S) (he.trans_le (hb _))

/-- Estimate an initial product segment before taking absolute values
over divisors. At most 2H additive shifts meet the kernel support. -/
theorem divisorShifts_prefix {T : ℝ} (ht : 8 ≤ T) {k : ℕ}
    (hs : 1 / 2 < movingSigma T k) (hs1 : movingSigma T k ≤ 1)
    (hy : 0 < movingScale T k) (hn : 1 ≤ movingLength T k)
    {H J X : ℕ} (hx : (X : ℝ) ≤ T * H) :
    |divisorShifts T (movingSigma T k) (movingScale T k) (movingLength T k) J X| ≤
      4 * H * (firstPoleFactor (movingSigma T k) (movingScale T k) (movingLength T k) - 1) := by
  let F := firstPoleFactor (movingSigma T k) (movingScale T k) (movingLength T k) - 1
  have hf : 0 ≤ F := sub_nonneg.mpr (firstPoleFactor_lower hs hy hn)
  have ht0 : 0 < T := by linarith
  rw [divisorShifts, Finset.sum_comm]
  trans ∑ i ∈ Finset.range (2 * J), if i < 2 * H then 2 * F else 0
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    split
    · apply le_trans _ (fixed_shift_budget hs hy hn X (i + 1))
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro m hm
      by_cases hw : shiftWeight T m (i + 1) = 0
      · rw [divisorRow, hw, mul_zero, abs_zero]
        positivity
      obtain ⟨hn', hm', _⟩ := support_above_one ht (Finset.mem_Icc.mp hm).1 (Nat.succ_pos i) hw
      have hq := (frozen_ratio ht (by linarith : 0 < movingSigma T k) hs1
        (by omega : 0 < m - (i + 1)) hm').1
      rw [divisorRow_eq hn', abs_mul, abs_mul, abs_of_nonneg
        (by positivity : 0 ≤ (((m - (i + 1) : ℕ) : ℝ) / m) ^ movingSigma T k)]
      apply (mul_le_of_le_one_right (by positivity) hq).trans
      apply (mul_le_mul (Complex.abs_re_le_norm _) (show |shiftWeight T m (i + 1)| ≤ 2
        from abs_kernel_le _) (abs_nonneg _) (norm_nonneg _)).trans
      rw [norm_mul, norm_star]
      linarith only [sq_nonneg (‖movingBandCoeff T k m‖ - ‖movingBandCoeff T k (m - (i + 1))‖)]
    · rename_i h
      rw [Finset.sum_eq_zero, abs_zero]
      intro m hm
      have hw : shiftWeight T m (i + 1) = 0 := by
        by_contra hne
        have hmul := (support_above_one ht (Finset.mem_Icc.mp hm).1 (Nat.succ_pos i) hne).2.1
        have hm' := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans hx
        have hi : 2 * (H : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * H ≤ i + 1)
        linarith only [hmul, hm', mul_le_mul_of_nonneg_right hi ht0.le]
      rw [divisorRow, hw, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hi : (Finset.range (2 * J)).filter (fun i => i < 2 * H) ⊆ Finset.range (2 * H) :=
    fun i h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have hc := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hi)
  rw [Finset.card_range] at hc
  push_cast at hc
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * F)).trans_eq
  unfold F
  ring

private theorem shiftBudget_sum {T : ℝ} (ht : 0 < T) {N : ℕ} (hn : (N : ℝ) ≤ T) :
    (∑ i ∈ Finset.range (18 * N), shiftBudget T (i + 1)) ≤ 80 := by
  unfold shiftBudget
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (Finset.range (18 * N)).filter (fun i => i + 1 ≤ 4) ⊆ Finset.range 4 := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  have hf := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at hf ⊢
  have hu : (N : ℝ) * (4 / T) ≤ 4 := by
    rw [← mul_div_assoc, div_le_iff₀ ht]
    linarith only [hn]
  linarith only [hf, hu]

def movingDivisorShifts (T : ℝ) (k : ℕ) : ℝ :=
  let N := movingLength T k
  divisorShifts T (movingSigma T k) (movingScale T k) N (9 * N) (eulerProductCut T N)

theorem movingDivisorShifts_error {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |linearShifts T k - movingDivisorShifts T k| ≤
        160 * (8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_ge_atTop (8 : ℝ), movingSharp_lengths hB,
    movingLength_bounds hB, moving_firstPole_bound hB] with T ht hl hn hp
  intro k hk hb
  obtain ⟨hs, hs1, hN, hy, _, _, _⟩ := hl k hk hb
  have ht0 : 0 < T := by linarith
  let N := movingLength T k
  let X := eulerProductCut T N
  let F := firstPoleFactor (movingSigma T k) (movingScale T k) (movingLength T k) - 1
  have hf0 : 0 ≤ F := sub_nonneg.mpr (firstPoleFactor_lower hs hy hN)
  have hf : F ≤ (8 * Real.exp 2 + 8) * Real.exp (-2 * (k : ℝ)) := by
    have h := hp k hk hb
    unfold movingFirstPole at h
    unfold F
    apply le_of_mul_le_mul_left _ ht0
    linarith only [h]
  rw [restrictedShift_sum ht k]
  unfold movingDivisorShifts divisorShifts
  dsimp only
  rw [← Nat.mul_assoc, show (2 : ℕ) * 9 = 18 by norm_num, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  trans ∑ i ∈ Finset.range (18 * N), shiftBudget T (i + 1) * (2 * F)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    have hi : 0 ≤ shiftBudget T (i + 1) := by unfold shiftBudget; split <;> positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (fixed_shift_budget hs hy hN X (i + 1)) hi)
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun m hm => shiftBudget_estimate ht (by linarith) hs1.le
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 (Nat.succ_pos i)
  · rw [← Finset.sum_mul]
    have ha := shiftBudget_sum ht0 (hn k hk hb).2.2.2
    change (∑ i ∈ Finset.range (18 * N), shiftBudget T (i + 1)) ≤ 80 at ha
    linarith only [mul_le_mul_of_nonneg_right ha hf0, hf]

end RiemannResearch.Analysis.ConreyBaluyot
