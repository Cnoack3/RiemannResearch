/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.EulerHeightTruncation
import RiemannResearch.Analysis.EulerCorrectedZeta
import RiemannResearch.Analysis.ConreyBaluyotProductTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Euler summation at a real product cutoff

Source: the moving energy question, EulerCorrectedZeta.value_error and
ConreyBaluyotProductTail.productHead_add_tail. The pole is kept with its
complex phase, so a later average in the product length saves another
factor of the height. No Dirichlet series on the evaluation line is used.
-/
noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.ConreyBaluyot

theorem dirichletWave_eq_cpow (σ t : ℝ) {n : ℕ} (hn : 0 < n) :
    dirichletWave σ t n = (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) := by
  rw [dirichletWave, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    show Complex.log (n : ℂ) = (Real.log n : ℂ) by norm_cast,
    Real.rpow_def_of_pos (by exact_mod_cast hn), Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def eulerPole (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (1 - s) / (s - 1)

theorem eulerPole_floor {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1) {x : ℝ} (hx : 2 ≤ x) :
    ‖eulerPole s ⌊x⌋₊ - eulerPole s x‖ ≤ (⌊x⌋₊ : ℝ) ^ (-s.re) := by
  let n := (⌊x⌋₊ : ℝ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ ⌊x⌋₊ from Nat.floor_pos.mpr (by linarith))
  have hn0 : 0 < n := by linarith
  have hnx : n ≤ x := Nat.floor_le (by linarith)
  have hdiff : eulerPole s n - eulerPole s x =
      ∫ u in n..x, (u : ℂ) ^ (-s) := by
    rw [integral_cpow]
    · unfold eulerPole
      rw [show -s + 1 = 1 - s by ring]
      rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg]
      ring
    · right
      exact ⟨fun h => hs1 (neg_injective h),
        by rw [uIcc_of_le hnx]; exact fun h => (not_le.mpr hn0) h.1⟩
  rw [hdiff]
  have hbound : ‖∫ u in n..x, (u : ℂ) ^ (-s)‖ ≤ n ^ (-s.re) * |x - n| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hnx] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hn0.trans hu.1), neg_re]
    exact Real.rpow_le_rpow_of_nonpos hn0 hu.1.le (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hnx)] at hbound
  have hlt : x < n + 1 := Nat.lt_floor_add_one _
  exact hbound.trans (mul_le_of_le_one_right (by positivity) (by linarith))

private theorem euler_real_cutoff_aux {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1)
    {x : ℝ} (hx : 2 ≤ x) {E : ℝ} (hE : 0 ≤ E)
    (hh : ‖riemannZeta s - EulerCorrectedZeta.zetaApprox ⌊x⌋₊ s‖ ≤
      E * (⌊x⌋₊ : ℝ) ^ (-s.re)) :
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) ^ (-s)) - eulerPole s x‖ ≤
      (2 + 2 * E) / Real.sqrt x := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hn' : 1 ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn
  have hnx : x ≤ 4 * (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hd := eulerPole_floor hs hs1 hx
  rw [EulerCorrectedZeta.zetaApprox_eq _ (by linarith)] at hh
  have ha : (⌊x⌋₊ : ℝ) ^ (-s.re) ≤ 2 / Real.sqrt x := by
    refine (Real.rpow_le_rpow_of_exponent_le hn' (show -s.re ≤ -(1/2) by linarith)).trans ?_
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div]
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by linarith))]
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_mul, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
    linarith
  have htri := (norm_add_le _ _).trans (add_le_add hh hd)
  unfold eulerPole at htri ⊢
  simp only [Complex.ofReal_natCast, sub_add_eq_sub_sub, ← add_sub_assoc, sub_add_cancel] at htri
  apply htri.trans
  have hm := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1 + E by positivity)
  linarith only [hm, show (1 + E) * (2 / Real.sqrt x) = (2 + 2 * E) / Real.sqrt x by ring]

theorem euler_real_cutoff {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1)
    {x : ℝ} (hx : 2 ≤ x) :
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) ^ (-s)) - eulerPole s x‖ ≤
      (4 + 4 * ‖s‖) / Real.sqrt x := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  exact (euler_real_cutoff_aux hs hs1 hx (by positivity : 0 ≤ 1 + 2 * ‖s‖)
    (EulerCorrectedZeta.value_error hn hs hs1)).trans_eq (by ring)

theorem euler_height_cutoff {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1)
    {x : ℝ} (hx : 2 ≤ x) (hl : 2 * ‖s + 1‖ + 1 ≤ x) :
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℂ) ^ (-s)) - eulerPole s x‖ ≤
      (14) / Real.sqrt x := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hl' : 2 * ‖s + 1‖ ≤ (⌊x⌋₊ : ℝ) := by linarith only [hl, Nat.lt_floor_add_one x]
  exact (euler_real_cutoff_aux hs hs1 hx (by norm_num : (0 : ℝ) ≤ 6)
    (EulerCellCancellation.height_truncation hs hs1 hn hl')).trans_eq (by ring)

private theorem cpow_prod_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x * y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ s := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (mul_pos hx hy).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
    ← Complex.ofReal_log (mul_pos hx hy).le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log hy.le, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add,
    add_mul, Complex.exp_add]

theorem dirichletWave_mul_pole {X u : ℝ} (hx : 0 < X) (hu : 0 < u)
    (σ t : ℝ) {d : ℕ} (hd : 0 < d) :
    let s := (σ : ℂ) + (t : ℂ) * I
    dirichletWave σ t d * eulerPole s (X * u / d) =
      (d : ℂ)⁻¹ * eulerPole s X * (u : ℂ) ^ (1 - s) := by
  intro s
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (d : ℂ) ^ (-s) = (d : ℂ) ^ (1 - s) / d := by
    rw [show -s = 1 - s - 1 by ring, Complex.cpow_sub _ _ hd', Complex.cpow_one]
  have hp := cpow_prod_pos hd0 (div_pos (mul_pos hx hu) hd0) (1 - s)
  rw [mul_div_cancel₀ _ hd0.ne', cpow_prod_pos hx hu, Complex.ofReal_natCast] at hp
  rw [dirichletWave_eq_cpow _ _ hd, he, eulerPole, eulerPole]
  calc
    _ = (d : ℂ)⁻¹ * ((d : ℂ) ^ (1 - s) * ((X * u / d : ℝ) : ℂ) ^ (1 - s)) / (s - 1) := by
      ring
    _ = _ := by rw [← hp]; ring

theorem norm_mellinRealCoeff_le_one {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {d : ℕ} (hd : 0 < d) : ‖(mellinRealCoeff σ y d : ℂ)‖ ≤ 1 := by
  rw [mellinRealCoeff_eq hy hd]
  exact norm_mollifierCoefficient_le_one_of_pos hσ hy hd

private theorem euler_row {σ y X u : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    (t : ℝ) {E L : ℝ} (hL : 2 ≤ L)
    (hE : 0 ≤ E) (hcut : ∀ x : ℝ, L ≤ x →
      let s := (σ : ℂ) + (t : ℂ) * I
      ‖riemannZeta s - (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, (j : ℂ) ^ (-s)) - eulerPole s x‖ ≤
        E / Real.sqrt x)
    (hu : 1 ≤ u) {d : ℕ} (hd : 0 < d) (hx : L * d ≤ X) :
    let s := (σ : ℂ) + (t : ℂ) * I
    let a := (mellinRealCoeff σ y d : ℂ)
    ‖a * dirichletWave σ t d * (riemannZeta s -
        ∑ j ∈ Finset.Icc 1 (⌊X * u⌋₊ / d), dirichletWave σ t j) -
      a * (d : ℂ)⁻¹ * eulerPole s X * (u : ℂ) ^ (1 - s)‖ ≤
      E / Real.sqrt X := by
  intro s a
  have hs : s.re = σ := by simp [s]
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx0 : 0 < X := lt_of_lt_of_le (mul_pos (by linarith) hd0) hx
  have hu0 := zero_lt_one.trans_le hu
  have hx' : X ≤ X * u := le_mul_of_one_le_right hx0.le hu
  have hm : L ≤ X * u / d := (le_div_iff₀ hd0).mpr (hx.trans hx')
  have hj : (∑ j ∈ Finset.Icc 1 (⌊X * u⌋₊ / d), dirichletWave σ t j) =
      ∑ j ∈ Finset.Icc 1 ⌊X * u / d⌋₊, (j : ℂ) ^ (-s) := by
    rw [Nat.floor_div_natCast]
    exact Finset.sum_congr rfl fun j hj => dirichletWave_eq_cpow _ _ (Finset.mem_Icc.mp hj).1
  have he : a * (d : ℂ)⁻¹ * eulerPole s X * (u : ℂ) ^ (1 - s) =
      a * dirichletWave σ t d * eulerPole s (X * u / d) := by
    rw [mul_assoc a (dirichletWave σ t d), dirichletWave_mul_pole hx0 hu0 σ t hd]
    dsimp [s]
    ring
  have hw : ‖dirichletWave σ t d‖ ≤ (Real.sqrt d)⁻¹ := by
    rw [dirichletWave_eq_cpow σ t hd, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hd0, neg_re, show ((σ : ℂ) + (t : ℂ) * I).re = σ from hs,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hd0.le]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  rw [he, ← mul_sub, hj, norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul (norm_mellinRealCoeff_le_one hσ hy hd) hw
    (norm_nonneg _) zero_le_one) (hcut _ hm)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [one_mul, Real.sqrt_div (by positivity)]
  have hdp := Real.sqrt_pos.mpr hd0
  rw [div_div_eq_mul_div, ← mul_div_assoc, inv_mul_eq_div, mul_div_cancel_right₀ _ hdp.ne']
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hx')

def poleRowSum (σ y : ℝ) (N : ℕ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 N, (mellinRealCoeff σ y d : ℂ) * (d : ℂ)⁻¹

theorem poleRowSum_bound {σ y : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y) (N : ℕ) :
    ‖poleRowSum σ y N‖ ≤ 1 + Real.log N := by
  have hh := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  apply (norm_sum_le _ _).trans
  refine le_trans (Finset.sum_le_sum ?_) hh
  intro d hd
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_of_le_one_left (by positivity)
    (norm_mellinRealCoeff_le_one hσ hy (Finset.mem_Icc.mp hd).1)

private theorem weightedZetaTail_aux {σ y X u : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    (t : ℝ) {E L : ℝ} (hL : 2 ≤ L)
    (hE : 0 ≤ E) (hcut : ∀ x : ℝ, L ≤ x →
      let s := (σ : ℂ) + (t : ℂ) * I
      ‖riemannZeta s - (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, (j : ℂ) ^ (-s)) - eulerPole s x‖ ≤
        E / Real.sqrt x)
    (hu : 1 ≤ u) {N : ℕ} (hx : L * N ≤ X) :
    let s := (σ : ℂ) + (t : ℂ) * I
    ‖weightedZetaTail σ y N ⌊X * u⌋₊ t -
      poleRowSum σ y N * eulerPole s X * (u : ℂ) ^ (1 - s)‖ ≤
      N * (E / Real.sqrt X) := by
  intro s
  rw [weightedZetaTail, poleRowSum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hcard : (Finset.Icc 1 N).card = N := by simp
  have he := Finset.sum_const (s := Finset.Icc 1 N) (E / Real.sqrt X)
  rw [hcard, nsmul_eq_mul] at he
  rw [← he]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd1,hdN⟩ := Finset.mem_Icc.mp hd
  exact euler_row hσ hy t hL hE hcut hu hd1
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hdN) (by linarith : 0 ≤ L)).trans hx)

theorem weightedZetaTail_real_cutoff {σ y X u : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    (t : ℝ) (ht : 0 < t) (hu : 1 ≤ u) {N : ℕ} (hx : 2 * N ≤ X) :
    let s := (σ : ℂ) + (t : ℂ) * I
    ‖weightedZetaTail σ y N ⌊X * u⌋₊ t -
      poleRowSum σ y N * eulerPole s X * (u : ℂ) ^ (1 - s)‖ ≤
      N * ((4 + 4 * ‖s‖) / Real.sqrt X) := by
  intro s
  have hs : 1 / 2 ≤ s.re := by simpa [s] using hσ.le
  have hs1 : s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    exact ht.ne' (by simpa [s] using hi)
  exact weightedZetaTail_aux hσ hy t le_rfl (by positivity : 0 ≤ 4 + 4 * ‖s‖)
    (fun _ h => euler_real_cutoff hs hs1 h) hu hx

theorem weightedZetaTail_height_cutoff {σ y X u : ℝ} (hσ : 1 / 2 < σ) (hy : 0 < y)
    {T t : ℝ} (ht : 4 ≤ T) (hit : T / 2 ≤ t) (ht' : t ≤ T) (hs' : σ ≤ 1)
    (hu : 1 ≤ u) {N : ℕ} (hx : 4 * T * N ≤ X) :
    let s := (σ : ℂ) + (t : ℂ) * I
    ‖weightedZetaTail σ y N ⌊X * u⌋₊ t -
      poleRowSum σ y N * eulerPole s X * (u : ℂ) ^ (1 - s)‖ ≤
      N * (14 / Real.sqrt X) := by
  intro s
  have hs : 1 / 2 ≤ s.re := by simpa [s] using hσ.le
  have hs1 : s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp [s] at hi
    linarith
  have hσ0 : 0 < σ := by linarith
  have ht0 : 0 < t := by linarith
  have hnorm : ‖s + 1‖ ≤ T + 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one]
    have hh := norm_add_le (σ : ℂ) ((t : ℂ) * I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hσ0, abs_of_pos ht0] at hh
    unfold s
    linarith only [hh,hs',ht']
  exact weightedZetaTail_aux hσ hy t (by linarith : 2 ≤ 4 * T)
    (by norm_num : (0 : ℝ) ≤ 14)
    (fun _ h => euler_height_cutoff hs hs1 (by linarith) (by linarith)) hu hx

end RiemannResearch.Analysis.ConreyBaluyot
