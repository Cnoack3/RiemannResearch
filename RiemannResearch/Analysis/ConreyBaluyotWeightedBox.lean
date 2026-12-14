/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotBoxAbel
import RiemannResearch.Analysis.ConreyBaluyotBoxMass
import RiemannResearch.Analysis.ConreyBaluyotReducedPartners
import Mathlib.Tactic.GCongr

/-!
# A weighted rectangular discrepancy bound for the real mollifier

We apply the Lambert multiple bound to the second index of the Fourier
term and to the first index of the boundary term. This saves a factor
N/(y(2σ−1)) before the gcd sum. The Fourier term is summable in g,
while the boundary term costs one harmonic sum.

Source: the moving detector problem and the imported finite CRT, Abel and
Lambert estimates. No distribution theorem for inverses is used.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate RiemannResearch.NumberTheory.DivisorIncidence

private theorem square_reciprocal_sum (N : ℕ) :
    ∑ g ∈ Finset.Icc 1 N, 1 / (g : ℝ) ^ 2 ≤ 2 := by
  let f := fun n : ℕ => 2 / ((n : ℝ) + 1)
  rw [sum_Icc_one]
  trans ∑ n ∈ Finset.range N, (f n - f (n+1))
  · apply Finset.sum_le_sum
    intro n _
    unfold f
    push_cast
    field_simp
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  rw [Finset.sum_range_sub']
  unfold f
  simpa using (sub_le_self (2 : ℝ) (by positivity : 0 ≤ 2 / ((N : ℝ) + 1)))

theorem mellin_multiples_mass {σ y : ℝ} (hs : 1 / 2 < σ) (hy : 0 < y)
    (hw : 1 / 2 ≤ (weight σ y).re) {g : ℕ} (hg : 0 < g) (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, |mellinRealCoeff σ y (d * g)| ≤
      16 * y * (2 * σ - 1) / g := by
  have hi : 1 ≤ (2 * σ - 1) * poleZeta σ := by
    rw [mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < 2 * σ - 1)).mp (weightZeta_power_bounds hs).1
  apply le_of_mul_le_mul_right _ (poleZeta_pos hs)
  apply (mellinRealCoeff_multiples_l1 hs hy hw hg M).trans
  rw [show 16 * y * (2 * σ - 1) / g = 16 * (y / g) * (2 * σ - 1) by ring]
  linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ y / (g : ℝ))]

private theorem grid_block (M J : ℕ) (W : ℕ → ℝ) (h0 : ∀ d, 0 ≤ W d)
    (h1 : ∀ d, 0 < d → W d ≤ 1) {A : ℝ} (ha : ∑ d ∈ Finset.Icc 1 M, W d ≤ A) :
    (∑ d ∈ Finset.Icc 1 M, ∑ e ∈ Finset.Icc 1 M, W d * W e * gridMass d e J) ≤
      A * (2 * (M : ℝ) * reciprocalMass M ^ 2 + 2 * J * reciprocalMass M) := by
  have hr := reciprocalMass_nonneg M
  simp only [gridMass, mul_add, Finset.sum_add_distrib]
  apply add_le_add
  · rw [Finset.sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e he
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (boxMass_sum (Finset.mem_Icc.mp he).2 (Finset.mem_Icc.mp he).1) (h0 e))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (h0 e) (h1 d (Finset.mem_Icc.mp hd).1)) (boxMass_nonneg d e)
  · apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d _
    unfold reciprocalMass
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (h0 d) (h1 e (Finset.mem_Icc.mp he).1))
      (by positivity : 0 ≤ 2 * (J : ℝ) / e)).trans_eq (by ring)

theorem weighted_grid_total {σ y : ℝ} (hs : 1 / 2 < σ) (hy : 0 < y)
    (hw : 1 / 2 ≤ (weight σ y).re) (N : ℕ) :
    (∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N,
      |mellinRealCoeff σ y d| * |mellinRealCoeff σ y e| *
        gridMass (d / Nat.gcd d e) (e / Nat.gcd d e) (9 * N)) ≤
    352 * N * y * (2 * σ - 1) * reciprocalMass N ^ 2 := by
  let R := reciprocalMass N
  let Y := 16 * y * (2 * σ - 1)
  have hr : 0 ≤ R := reciprocalMass_nonneg N
  have hδ : 0 < 2 * σ - 1 := by linarith
  have hy' : 0 ≤ Y := by unfold Y; positivity
  rw [sum_gcd_classes N (fun g d e => |mellinRealCoeff σ y d| * |mellinRealCoeff σ y e| *
    gridMass (d / g) (e / g) (9 * N))]
  calc
    _ ≤ ∑ g ∈ Finset.Icc 1 N, (2 * N * Y * R ^ 2 * (1 / (g : ℝ) ^ 2) +
          18 * N * Y * R * (1 / (g : ℝ))) := by
      apply Finset.sum_le_sum
      intro g hg
      have hg0 : 0 < g := (Finset.mem_Icc.mp hg).1
      let M := N / g
      let W := fun d => |mellinRealCoeff σ y (d * g)|
      have h1 (d : ℕ) (hd : 0 < d) : W d ≤ 1 := by
        simpa only [W, Complex.norm_real, Real.norm_eq_abs] using
          norm_mellinRealCoeff_le_one hs hy (Nat.mul_pos hd hg0)
      apply le_trans _ ((grid_block M (9*N) W (fun _ => abs_nonneg _) h1
        (mellin_multiples_mass hs hy hw hg0 M)).trans ?_)
      · apply Finset.sum_le_sum
        intro D _
        apply Finset.sum_le_sum
        intro E _
        simp only [Nat.mul_div_cancel _ hg0]
        split
        · exact le_rfl
        · exact mul_nonneg (by unfold W; positivity) (gridMass_nonneg _ _ _)
      have hm : (M : ℝ) ≤ (N : ℝ) / g := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N g
      have hmr : reciprocalMass M ≤ R :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl
          (show M ≤ N from Nat.div_le_self _ _)) (by intros; positivity)
      have hm0 := reciprocalMass_nonneg M
      trans Y / g * (2 * ((N : ℝ) / g) * R ^ 2 + 2 * ((9 * N : ℕ) : ℝ) * R)
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        gcongr
      push_cast
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      apply (add_le_add (mul_le_mul_of_nonneg_left (square_reciprocal_sum N)
        (by positivity : 0 ≤ 2 * N * Y * R ^ 2)) le_rfl).trans_eq
      unfold Y R reciprocalMass
      ring

theorem residueRows_weighted_box {T σ y : ℝ} (ht : 0 < T) (hs : 1 / 2 < σ) (hy : 0 < y)
    (hw : 1 / 2 ≤ (weight σ y).re) (N : ℕ) {H X : ℕ} (hH : 1 ≤ H)
    (hx : ⌊T * H⌋₊ ≤ X) (hx' : (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ)) :
    |residueRows T σ y N (9 * N) X - residueRows T σ y N (9 * N) ⌊T * H⌋₊| ≤
      31680 * (T * H) ^ (-(2 * σ)) * N * y * (2 * σ - 1) * reciprocalMass N ^ 2 := by
  let C := 90 * (T * H) ^ (-(2 * σ))
  have hC : 0 ≤ C := by unfold C; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left (weighted_grid_total hs hy hw N) hC).trans_eq ?_)
  · unfold residueRows
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro d hd
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro e he
    rw [← mul_sub, abs_mul, abs_mul]
    apply (mul_le_mul_of_nonneg_left
      (residueError_box_sharp ht (by linarith : 1 ≤ 2 * σ)
        (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1 hH hx hx')
      (by positivity : 0 ≤ |mellinRealCoeff σ y d| * |mellinRealCoeff σ y e|)).trans_eq
    unfold C
    ring
  · unfold C
    ring

#print axioms weighted_grid_total
#print axioms residueRows_weighted_box

end RiemannResearch.Analysis.ConreyBaluyot
