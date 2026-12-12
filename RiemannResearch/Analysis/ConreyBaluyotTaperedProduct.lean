/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotRealCutoff
import RiemannResearch.Analysis.ConreyBaluyotProductTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A finite tapered product for the moving mean square

Source: the moving energy question and EulerCorrectedZeta.value_error.
Average the actual product cutoff Xu over 1 ≤ u ≤ 2. The Euler pole
is integrated before taking its norm. The multiplier is one through X,
then decreases linearly to zero at 2X.
-/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot

theorem averagedPole_bound {s : ℂ} (hs : 1 / 2 ≤ s.re)
    {X T : ℝ} (hx : 1 ≤ X) (ht : 0 < T) (hi : T / 2 ≤ s.im) :
    ‖eulerPole s X * (∫ u : ℝ in 1..2, (u : ℂ) ^ (1 - s))‖ ≤
      20 * Real.sqrt X / T ^ 2 := by
  have hx0 : 0 < X := by linarith
  have h1 : T / 2 ≤ ‖s - 1‖ := by
    have h := (le_abs_self (s - 1).im).trans (Complex.abs_im_le_norm _)
    exact hi.trans (by simpa using h)
  have h2 : T / 2 ≤ ‖1 - s + 1‖ := by
    have he := (neg_le_abs (1 - s + 1).im).trans (Complex.abs_im_le_norm _)
    exact hi.trans (by simpa using he)
  have hc : 1 - s ≠ -1 := by
    intro h
    rw [h, neg_add_cancel, norm_zero] at h2
    linarith
  rw [integral_cpow (Or.inr ⟨hc, by norm_num [uIcc]⟩), norm_mul, eulerPole, norm_div,
    norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re]
  have he : ‖((2 : ℝ) : ℂ) ^ (1 - s + 1) - ((1 : ℝ) : ℂ) ^ (1 - s + 1)‖ ≤ 5 := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2),
      Complex.ofReal_one, Complex.one_cpow, norm_one, add_re, sub_re, one_re]
    have hb := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 - s.re + 1 ≤ 2 by linarith)
    rw [Real.rpow_two] at hb
    linarith
  have hp : X ^ (1 - s.re) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ ≤ Real.sqrt X / (T / 2) * (5 / (T / 2)) := by gcongr
    _ = _ := by
      field_simp
      ring

def taperGate (X : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if (n : ℝ) ≤ X * u then 1 else 0

def taperWeight (X : ℝ) (n : ℕ) : ℝ :=
  ∫ u in (1 : ℝ)..2, taperGate X n u

theorem taperGate_mono {X : ℝ} (hx : 0 ≤ X) (n : ℕ) : Monotone (taperGate X n) := by
  intro u v huv
  unfold taperGate
  have hh := mul_le_mul_of_nonneg_left huv hx
  split_ifs <;> linarith

theorem taperWeight_abs_le (X : ℝ) (n : ℕ) : |taperWeight X n| ≤ 1 := by
  have h : ‖∫ u in (1 : ℝ)..2, taperGate X n u‖ ≤ 1 * |(2 : ℝ) - 1| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u _
    unfold taperGate
    split_ifs <;> norm_num
  norm_num [Real.norm_eq_abs] at h
  exact h

theorem taperWeight_one {X : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ X) : taperWeight X n = 1 := by
  have hx : 0 ≤ X := (Nat.cast_nonneg n).trans hn
  unfold taperWeight
  trans (∫ _ in (1 : ℝ)..2, (1 : ℝ))
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
    exact if_pos (hn.trans (le_mul_of_one_le_right hx hu.1))
  · norm_num

def taperedCoeff (σ y : ℝ) (N : ℕ) (X : ℝ) (n : ℕ) : ℂ :=
  (taperWeight X n : ℂ) * centeredProductCoeff σ y N n

def taperedProduct (σ y : ℝ) (N : ℕ) (X t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, taperedCoeff σ y N X n *
    exp (I * t * (-Real.log n))

/-- Finite representation of the average, with the integrability needed to subtract the pole. -/
theorem taperedProduct_eq_integral (σ y : ℝ) (N : ℕ) {X : ℝ} (hx : 0 < X) (t : ℝ) :
    IntervalIntegrable (fun u => productHead σ y N ⌊X * u⌋₊ t) volume (1 : ℝ) 2 ∧
    (∫ u in (1 : ℝ)..2, productHead σ y N ⌊X * u⌋₊ t) = taperedProduct σ y N X t := by
  let c := fun n : ℕ => centeredProductCoeff σ y N n * exp (I * t * (-Real.log n))
  let f := fun (n : ℕ) (u : ℝ) => (taperGate X n u : ℂ) * c n
  let S := Finset.Icc 1 ⌊2 * X⌋₊
  have hi (n : ℕ) (_ : n ∈ S) : IntervalIntegrable (f n) volume 1 2 := by
    have h : IntervalIntegrable (taperGate X n) volume 1 2 :=
      (taperGate_mono hx.le n).intervalIntegrable
    have ho : IntervalIntegrable (fun x => (taperGate X n x : ℂ)) volume 1 2 :=
      ⟨h.1.ofReal, h.2.ofReal⟩
    exact ho.mul_const _
  have he (u : ℝ) (hu : u ∈ uIcc (1 : ℝ) 2) :
      productHead σ y N ⌊X * u⌋₊ t = ∑ n ∈ S, f n u := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
    have hu0 : 0 < u := by linarith only [hu.1]
    have hxu : ⌊X * u⌋₊ ≤ ⌊2 * X⌋₊ := by
      apply Nat.floor_mono
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hu.2 hx.le
    have hset : Finset.Icc 1 ⌊X * u⌋₊ = S.filter (fun n : ℕ => (n : ℝ) ≤ X * u) := by
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_Icc, ← Nat.le_floor_iff (mul_pos hx hu0).le]
      omega
    rw [productHead, hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    unfold f taperGate c
    split_ifs <;> simp
  constructor
  · refine (IntervalIntegrable.sum S hi).congr ?_
    intro u hu
    rw [Finset.sum_apply]
    exact (he u (uIoc_subset_uIcc hu)).symm
  · rw [intervalIntegral.integral_congr he, intervalIntegral.integral_finsetSum hi]
    apply Finset.sum_congr rfl
    intro n _
    have h : IntervalIntegrable (taperGate X n) volume 1 2 :=
      (taperGate_mono hx.le n).intervalIntegrable
    have ho : (∫ u in (1 : ℝ)..2, (taperGate X n u : ℂ)) = (taperWeight X n : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm h
    unfold f
    rw [intervalIntegral.integral_mul_const, ho, taperedCoeff, mul_assoc]

private theorem taperedProduct_aux {σ y X T t : ℝ} (hσ : 1 / 2 < σ)
    (hy : 1 < y) {N : ℕ} (hn : 1 ≤ N) (hx : 2 * N ≤ X)
    (ht : 2 ≤ T) (hit : T / 2 ≤ t) {E : ℝ}
    (hcut : ∀ u : ℝ, 1 ≤ u →
      let s := (σ : ℂ) + (t : ℂ) * I
      ‖weightedZetaTail σ y N ⌊X * u⌋₊ t -
        poleRowSum σ y N * eulerPole s X * (u : ℂ) ^ (1 - s)‖ ≤ N * (E / Real.sqrt X)) :
    let s := (σ : ℂ) + (t : ℂ) * I
    ‖riemannZeta s * integerMollifier σ y N s - 1 - taperedProduct σ y N X t‖ ≤
      N * (E / Real.sqrt X) + (1 + Real.log N) * (20 * Real.sqrt X / T ^ 2) := by
  intro s
  let A := riemannZeta s * integerMollifier σ y N s - 1
  let P := fun u : ℝ => productHead σ y N ⌊X * u⌋₊ t
  let D := poleRowSum σ y N * eulerPole s X
  let U := fun u : ℝ => (u : ℂ) ^ (1 - s)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hx1 : 1 ≤ X := by linarith only [hx, hn1]
  have hx0 : 0 < X := by linarith
  have ht0 : 0 < T := by linarith
  have hsr : 1 / 2 ≤ s.re := by simpa [s] using hσ.le
  have hsi : T / 2 ≤ s.im := by simpa [s] using hit
  have he : ‖∫ u in (1 : ℝ)..2, A - P u - D * U u‖ ≤
      N * (E / Real.sqrt X) * |(2 : ℝ) - 1| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
    have hux := Nat.floor_pos.mpr (one_le_mul_of_one_le_of_one_le hx1 hu.1.le)
    have hid : A - P u = weightedZetaTail σ y N ⌊X * u⌋₊ t :=
      sub_eq_iff_eq_add'.mpr (productHead_add_tail hσ hy hn hux t)
    rw [hid]
    exact hcut u hu.1.le
  obtain ⟨hP,havg⟩ := taperedProduct_eq_integral σ y N hx0 t
  have hU : IntervalIntegrable U volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hu0 (u : ℝ) (hu : u ∈ Icc (1 : ℝ) 2) : 0 < u := zero_lt_one.trans_le hu.1
    have hl := Real.continuousOn_log.mono (show Icc (1 : ℝ) 2 ⊆ {u : ℝ | u ≠ 0} from
      fun u hu => (hu0 u hu).ne')
    have hcont : ContinuousOn (fun u : ℝ => exp ((Real.log u : ℂ) * (1 - s))) (Icc 1 2) :=
      continuous_exp.comp_continuousOn ((continuous_ofReal.comp_continuousOn hl).mul
        continuousOn_const)
    apply hcont.congr
    intro u hu
    rw [show U u = _ from (Complex.cpow_def_of_ne_zero
      (show (u : ℂ) ≠ 0 by exact_mod_cast (hu0 u hu).ne') (1 - s)),
      ← Complex.ofReal_log (hu0 u hu).le]
  have hA : IntervalIntegrable (fun _ : ℝ => A) volume 1 2 := intervalIntegrable_const
  unfold P at he
  rw [intervalIntegral.integral_sub (hA.sub hP) (hU.const_mul D),
    intervalIntegral.integral_sub hA hP, havg, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, show (2 : ℝ) - 1 = 1 by norm_num,
    one_smul, abs_one, mul_one] at he
  have hb : ‖D * (∫ u in (1 : ℝ)..2, U u)‖ ≤
      (1 + Real.log N) * (20 * Real.sqrt X / T ^ 2) := by
    unfold D
    rw [mul_assoc, norm_mul]
    exact mul_le_mul (poleRowSum_bound hσ (zero_lt_one.trans hy) N)
      (averagedPole_bound hsr hx1 ht0 hsi) (norm_nonneg _)
      (by linarith [Real.log_nonneg hn1])
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he hb)

/-- Pointwise error after averaging the pole, uniform throughout the height interval. -/
theorem taperedProduct_error {σ y X T t : ℝ} (hσ : 1 / 2 < σ) (hs : σ ≤ 1)
    (hy : 1 < y) {N : ℕ} (hn : 1 ≤ N) (hx : 2 * N ≤ X)
    (ht : 2 ≤ T) (hit : T / 2 ≤ t) (hit' : t ≤ T) :
    let s := (σ : ℂ) + (t : ℂ) * I
    ‖riemannZeta s * integerMollifier σ y N s - 1 - taperedProduct σ y N X t‖ ≤
      N * (12 * T / Real.sqrt X) + (1 + Real.log N) * (20 * Real.sqrt X / T ^ 2) := by
  intro s
  have ht' : 0 < t := by linarith
  have hσ0 : 0 < σ := by linarith
  have hnorm : 4 + 4 * ‖s‖ ≤ 12 * T := by
    have hh := norm_add_le (σ : ℂ) ((t : ℂ) * I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ0, abs_of_pos ht'] at hh
    unfold s
    linarith only [hs, ht, hit', hh]
  apply taperedProduct_aux hσ hy hn hx ht hit
  intro u hu
  exact (weightedZetaTail_real_cutoff hσ (zero_lt_one.trans hy) t ht' hu hx).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm (by positivity))
      (Nat.cast_nonneg _))

/-- The Euler cell estimate shortens the admissible length to a multiple of TN. -/
theorem taperedProduct_height_error {σ y X T t : ℝ} (hσ : 1 / 2 < σ) (hs : σ ≤ 1)
    (hy : 1 < y) {N : ℕ} (hn : 1 ≤ N) (hx : 4 * T * N ≤ X)
    (ht : 4 ≤ T) (hit : T / 2 ≤ t) (hit' : t ≤ T) :
    let s := (σ : ℂ) + (t : ℂ) * I
    ‖riemannZeta s * integerMollifier σ y N s - 1 - taperedProduct σ y N X t‖ ≤
      N * (14 / Real.sqrt X) + (1 + Real.log N) * (20 * Real.sqrt X / T ^ 2) := by
  have h2 : 2 * N ≤ X := (mul_le_mul_of_nonneg_right
    (by linarith : 2 ≤ 4 * T) (Nat.cast_nonneg _)).trans hx
  exact taperedProduct_aux hσ hy hn h2 (by linarith) hit (E := 14)
    (fun _ hu => weightedZetaTail_height_cutoff hσ (zero_lt_one.trans hy) ht hit hit' hs hu hx)

end RiemannResearch.Analysis.ConreyBaluyot
