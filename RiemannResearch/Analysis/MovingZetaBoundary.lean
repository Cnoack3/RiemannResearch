/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.EulerCorrectedZeta
import RiemannResearch.RH.WeilExplicitFormula.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Horizontal side bounds for the first moment

The finite Euler summation error at N = ceil(T) suffices for a square
root bound on both horizontal sides, from the critical line to 2.
Source: the moving detector problem and EulerCorrectedZeta.value_error.
-/

noncomputable section
open Complex Zeta23
namespace RiemannResearch.Analysis.ConreyBaluyot

theorem moving_dirichlet_sqrt_bound (N : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ 1) {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ z‖ ≤ 2 * Real.sqrt N := by
  have he : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ioc]
    omega
  rw [he]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (Cheb.sum_one_div_sqrt_le N)
  apply Finset.sum_le_sum
  intro n hn
  have hn0 := (Finset.mem_Ioc.mp hn).1
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hnorm : ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hnp z
  rw [norm_div,hnorm,Real.sqrt_eq_rpow]
  apply (div_le_div_of_nonneg_right (ha n hn0) (by positivity)).trans
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hn1 hz)

theorem moving_zeta_sqrt_bound {T : ℝ} (ht : 2 ≤ T) {z : ℂ}
    (hx : 1 / 2 ≤ z.re) (hx' : z.re ≤ 2) (hy : T / 2 ≤ z.im) (hy' : z.im ≤ T) :
    ‖riemannZeta z‖ ≤ 16 * Real.sqrt T := by
  let N := ⌈T⌉₊
  have ht0 : 0 < T := by linarith only [ht]
  have hn : T ≤ (N : ℝ) := Nat.le_ceil _
  have hn1 : (1 : ℝ) ≤ N := by linarith only [ht,hn]
  have hn0 : (0 : ℝ) < N := by linarith only [hn1]
  have hn' : 1 ≤ N := by exact_mod_cast hn1
  have hhi : (N : ℝ) ≤ 4 * T := by
    unfold N
    linarith only [Nat.ceil_lt_add_one ht0.le,ht]
  have hz : ‖z‖ ≤ 2 * T := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg (by linarith only [hx] : 0 ≤ z.re),
      abs_of_nonneg (by linarith only [ht,hy] : 0 ≤ z.im)] at h
    linarith only [h,ht,hx',hy']
  have hp : 1 ≤ ‖z - 1‖ := by
    have h := (le_abs_self _).trans (Complex.abs_im_le_norm (z - 1))
    rw [sub_im,one_im] at h
    linarith only [h,hy,ht]
  have hz1 : z ≠ 1 := by
    intro e
    rw [e,sub_self,norm_zero] at hp
    norm_num at hp
  have he := EulerCorrectedZeta.value_error hn' hx hz1
  have hs := Real.sqrt_pos.mpr hn0
  have he' : (1 + 2 * ‖z‖) * (N : ℝ) ^ (-z.re) ≤ 5 * Real.sqrt N := by
    apply (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hx))
      (by positivity : 0 ≤ 1 + 2 * ‖z‖)).trans
    rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    apply (div_le_iff₀ hs).mpr
    rw [mul_assoc,← sq,Real.sq_sqrt hn0.le]
    linarith only [hz,hn,hn1]
  have hb : ‖(N : ℂ) ^ (1 - z) / (z - 1)‖ ≤ Real.sqrt N := by
    rw [norm_div]
    apply (div_le_self (norm_nonneg _) hp).trans
    have hc : ‖(N : ℂ) ^ (1 - z)‖ = (N : ℝ) ^ (1 - z).re :=
      Complex.norm_cpow_eq_rpow_re_of_pos hn0 (1 - z)
    rw [hc, sub_re, one_re, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hx])
  have hsum := moving_dirichlet_sqrt_bound N (fun _ => 1) (by simp) hx
  simp only [one_div,← Complex.cpow_neg] at hsum
  have hmain : ‖EulerCorrectedZeta.zetaApprox N z‖ ≤ 3 * Real.sqrt N := by
    rw [EulerCorrectedZeta.zetaApprox_eq N (by linarith only [hx] : 0 < z.re)]
    exact (norm_add_le _ _).trans (by linarith only [hsum,hb])
  have hr : Real.sqrt N ≤ 2 * Real.sqrt T := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt ht0.le]
    linarith only [hhi]
  exact (norm_le_norm_sub_add (riemannZeta z) (EulerCorrectedZeta.zetaApprox N z)).trans
    (by linarith only [he.trans he',hmain,hr])

end RiemannResearch.Analysis.ConreyBaluyot
