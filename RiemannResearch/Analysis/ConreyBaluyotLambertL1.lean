/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotLambertMain
import RiemannResearch.Analysis.ConreyBaluyotPowerTail
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.ConreyBaluyotReducedProducts

/-!
# Total absolute mass of the actual moving coefficients

After multiplication by the normalizing zeta factor, summing the
Lambert series over the divisor costs at most 4y/n in row n.
The remaining series is bounded by zeta at 2, independently of σ
and of the cutoff N. This saves an entire pole on each side.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open RiemannResearch.NumberTheory.DivisorIncidence

private theorem dilated_lambert_decay {t : ℝ} (ht : 0 < t) :
    lambertFactor t ≤ 2 * Real.exp (-(t / 2)) := by
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  unfold lambertFactor
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he (Real.exp_pos _)]
  have h := Real.add_one_le_exp (t / 2)
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (t / 2)).le
  rw [← Real.exp_add, show t / 2 + t / 2 = t by ring] at hh
  linarith only [hh, h, ht]

theorem dilated_lambert_sum {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, lambertFactor (x / (y / d))) ≤ 4 * y / x := by
  let t := x / (2 * y)
  let v := fun i : ℕ => Real.exp (-(i * t))
  have ht : 0 < t := by unfold t; positivity
  have ha (i : ℕ) : t * v (i + 1) ≤ v i - v (i + 1) := by
    have he : Real.exp t * v (i + 1) = v i := by
      unfold v
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t)
      (show 0 ≤ v (i + 1) from (Real.exp_pos _).le)
    linarith only [hm, he]
  rw [sum_Icc_one]
  apply le_of_mul_le_mul_left _ ht
  rw [Finset.mul_sum]
  trans ∑ i ∈ Finset.range N, 2 * (v i - v (i + 1))
  · apply Finset.sum_le_sum
    intro i _
    have hb : lambertFactor (x / (y / ((i + 1 : ℕ) : ℝ))) ≤ 2 * v (i + 1) := by
      have h := dilated_lambert_decay (by positivity : 0 < x / (y / ((i + 1 : ℕ) : ℝ)))
      rw [show x / (y / ((i + 1 : ℕ) : ℝ)) / 2 = ((i + 1 : ℕ) : ℝ) * t by
        unfold t; field_simp] at h
      exact h
    linarith only [mul_le_mul_of_nonneg_left hb ht.le, ha i]
  rw [← Finset.mul_sum, Finset.sum_range_sub', show v 0 = 1 by simp [v],
    show t * (4 * y / x) = 2 by unfold t; field_simp; norm_num]
  linarith only [show 0 < v N from Real.exp_pos _]

private theorem finite_lambert_hasSum {σ y : ℝ} (hs : 1 / 2 < σ) (hy : 0 < y)
    (S : Finset ℕ) (hS : ∀ d ∈ S, 0 < d) :
    HasSum (fun n : ℕ => ∑ d ∈ S, ((n : ℝ) + 1) ^ (-(2 * σ)) *
      lambertFactor (((n : ℝ) + 1) / (y / d)))
      (∑ d ∈ S, (weight σ (y / d)).re * poleZeta σ) := by
  apply hasSum_sum (f := fun d n : ℕ => ((n : ℝ) + 1) ^ (-(2 * σ)) *
    lambertFactor (((n : ℝ) + 1) / (y / d)))
  intro d hd
  have h0 := hS d hd
  exact (weight_lambert_mass_hasSum hs (by positivity : 0 < y / (d : ℝ))).2

theorem total_lambert_mass {σ y : ℝ} (hs : 1 / 2 < σ) (hy : 0 < y) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, (weight σ (y / d)).re * poleZeta σ) ≤ 8 * y := by
  have h := finite_lambert_hasSum hs hy (Finset.Icc 1 N)
    (fun d hd => (Finset.mem_Icc.mp hd).1)
  have hz := (weight_lambert_mass_hasSum (by norm_num : (1 : ℝ) / 2 < 1) hy).1
  have hn : poleZeta 1 ≤ 2 := by
    apply (weightZeta_power_bounds (by norm_num : (1 : ℝ) / 2 < 1)).2.trans
    norm_num
  trans 4 * y * poleZeta 1
  · apply hasSum_le _ h (hz.mul_left (4 * y))
    intro n
    let x := (n : ℝ) + 1
    have hx : 0 < x := by unfold x; positivity
    have hx' : 1 ≤ x := by unfold x; simp
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (dilated_lambert_sum hx hy N)
      (by positivity : 0 ≤ x ^ (-(2 * σ)))).trans
    apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx'
      (by linarith : -(2 * σ) ≤ -1)) (by positivity : 0 ≤ 4 * y / x)).trans_eq
    change x ^ (-(1 : ℝ)) * (4 * y / x) = 4 * y * x ^ (-(2 * (1 : ℝ)))
    rw [Real.rpow_neg hx.le, Real.rpow_one, Real.rpow_neg hx.le, mul_one, Real.rpow_two]
    field_simp
  · linarith only [mul_le_mul_of_nonneg_left hn hy.le]

theorem mellinRealCoeff_l1 {σ y : ℝ} (hs : 1 / 2 < σ) (hy : 0 < y)
    (hw : 1 / 2 ≤ (weight σ y).re) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, |mellinRealCoeff σ y d|) * poleZeta σ ≤ 16 * y := by
  have hw0 : 0 < (weight σ y).re := by linarith
  trans 2 * ∑ d ∈ Finset.Icc 1 N, (weight σ (y / d)).re * poleZeta σ
  · rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hd0 := (Finset.mem_Icc.mp hd).1
    have ha := weight_re_pos_of_pos hs (by positivity : 0 < y / (d : ℝ))
    have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> norm_num [h]
    rw [mellinRealCoeff, abs_mul, abs_of_pos (div_pos ha hw0), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (poleZeta_pos hs).le
    apply (mul_le_of_le_one_left (div_pos ha hw0).le hm).trans
    rw [div_le_iff₀ hw0]
    linarith only [mul_le_mul_of_nonneg_left hw ha.le]
  · linarith only [total_lambert_mass hs hy N]

theorem rowPowerHead_pole {σ : ℝ} (hs : 1 / 2 < σ) (N : ℕ) :
    rowPowerHead (2 * σ) N ≤ poleZeta σ := by
  have h := rowPower_total (by linarith : 1 < 2 * σ) N
  rw [show 2 * σ / 2 = σ by ring] at h
  exact (le_add_of_nonneg_right (rowPowerTail_nonneg _ _)).trans_eq h

theorem residueError_pole {T σ : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (J X : ℕ) :
    |residueError T (2 * σ) J X d e| ≤ 24 * T ^ (-(2 * σ)) * poleZeta σ := by
  apply (residueError_le ht (by linarith) (by linarith) hd he J X).trans
  have h1 : (1 : ℝ) ≤ Nat.gcd d e := Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_left _ hd)
  have ha := rowPowerHead_nonneg (2 * σ) (2 * J)
  apply (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos h1
    (by linarith))).trans
  exact mul_le_mul_of_nonneg_left (rowPowerHead_pole hs _) (by positivity)

theorem residueRows_l1 {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hs' : σ ≤ 1)
    (hy : 0 < y) (hw : 1 / 2 ≤ (weight σ y).re) (N J X : ℕ) :
    |residueRows T σ y N J X| ≤ 6144 * T ^ (-(2 * σ)) * y ^ 2 * (2 * σ - 1) := by
  let A := ∑ d ∈ Finset.Icc 1 N, |mellinRealCoeff σ y d|
  let Z := poleZeta σ
  have hz : 0 < Z := poleZeta_pos hs
  have h0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha : A * Z ≤ 16 * y := mellinRealCoeff_l1 hs hy hw N
  have hi : 1 ≤ (2 * σ - 1) * Z := by
    rw [mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < 2 * σ - 1)).mp (weightZeta_power_bounds hs).1
  have hb : A ≤ 16 * y * (2 * σ - 1) := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [ha, mul_le_mul_of_nonneg_left hi hy.le]
  trans A * A * (24 * T ^ (-(2 * σ)) * Z)
  · unfold residueRows A
    rw [Finset.sum_mul, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mul_sum, Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e he
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (residueError_pole ht hs hs' (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1 J X)
      (by positivity)
  · have h := mul_le_mul ha hb h0 (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ T ^ (-(2 * σ)))]

end RiemannResearch.Analysis.ConreyBaluyot
