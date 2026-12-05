/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SixLineGapWeights
import RiemannResearch.Analysis.IntegerPrimeDirichletTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! # An absolute bound for the signed Euler term of the six-line zero detector

The six frequencies at each integer are combined before taking absolute
values. All six vertical lines have the same phase at that integer. -/

noncomputable section
open Complex ArithmeticFunction
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.SixLineGap

open IntegerPrimeDirichletTail

def weight (n : ℕ) := six (fun s => 1 / (n : ℝ)^s)

private def angle (n : ℕ) (t : ℝ) := Complex.exp (-I * (t : ℂ) * (Real.log n : ℂ))

private theorem term_eq {s : ℕ} (hs : 3 ≤ s) (n : ℕ) (t : ℝ) :
    LSeries.term (fun j => (Λ j : ℂ)) (line s t) n = (coeff s n : ℂ) * angle n t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff, LSeries.term, angle]
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hex : -(line s t) = -(s : ℂ) + -(I * t) := by unfold line; ring
  have hph : (n : ℂ) ^ (-(I * t)) = angle n t := by
    rw [Complex.cpow_def_of_ne_zero hnC, angle]
    congr 1
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hnR.le]
    ring
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hex,
    Complex.cpow_add _ _ hnC, Complex.cpow_neg, Complex.cpow_natCast, hph]
  have hc : (coeff s n : ℂ) = (Λ n : ℂ) / (n:ℂ)^s := by
    simp only [coeff, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hc, div_eq_mul_inv]; ring

private theorem euler_hasSum (t : ℝ) {s : ℕ} (hs : 3 ≤ s) :
    HasSum (fun n : ℕ => coeff s n * (angle n t).re)
      (-(logDeriv riemannZeta (line s t)).re) := by
  have hs' : 1 < (line s t).re := by simp; exact_mod_cast (by omega : 1 < s)
  have he : -logDeriv riemannZeta (line s t) = LSeries (fun j => (Λ j : ℂ)) (line s t) := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs'
    rw [logDeriv, Pi.div_apply, h]; ring
  have H : HasSum (fun n => LSeries.term (fun j => (Λ j : ℂ)) (line s t) n)
      (-logDeriv riemannZeta (line s t)) := by
    rw [he]; exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs').hasSum
  simpa only [term_eq hs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re] using Complex.hasSum_re H

private theorem weight_tail {n : ℕ} (hn : 33 ≤ n) : |weight n| ≤ 201 / (n:ℝ)^3 := by
  let a : ℝ := n
  have ha : 33 ≤ a := by dsimp [a]; exact_mod_cast hn
  have hpos : 0 < a := by linarith
  let x := a^2
  let z := x-25
  have hz : 0 ≤ z := by dsimp [z,x]; nlinarith
  have hx : x = z + 25 := by dsimp [z]; ring
  let p := -201*x^5 + 5734*x^4 - 18990*x^3 + 26549*x^2 - 17431*x + 4439
  have hw : weight n = p / a^13 := by
    change six (fun s => 1/a^s) = p / a^13
    unfold six; dsimp [p,x]; field_simp; ring
  have hr : 201 / a^3 = 201*x^5 / a^13 := by dsimp [x]; field_simp
  change |weight n| ≤ 201 / a^3
  rw [hw, hr, abs_div, abs_of_pos (pow_pos hpos _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  constructor
  · apply sub_nonneg.mp
    dsimp only [p]; rw [hx]; ring_nf; positivity
  · apply sub_nonneg.mp
    dsimp only [p]; rw [hx]; ring_nf; positivity

private def headCap (n : ℕ) : ℝ :=
  if n ∈ [0,1,6,10,12,14,18,20,22,24,26,28,30] then 0 else
  if n = 3 then 11/10 else if n = 2 ∨ n = 4 then 694/1000 else
  if n ≤ 8 then 3*(694/1000) else if n ≤ 16 then 4*(694/1000) else 5*(694/1000)

private theorem lambda_le_cap {n : ℕ} (hn : n ≤ 32) : Λ n ≤ headCap n := by
  have h2 : Real.log 2 ≤ 694/1000 := by linarith only [Real.log_two_lt_d9]
  have h3 : Real.log 3 ≤ 11/10 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h := Real.sum_le_exp_of_nonneg (x := (11/10 : ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  unfold headCap
  split_ifs with h0 hthree hsmall h8 h16
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;>
      exact (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (by decide)).le
  · subst n; exact (ArithmeticFunction.vonMangoldt_le_log (n:=3)).trans (by simpa using h3)
  · rcases hsmall with h|h <;> subst n
    · exact (ArithmeticFunction.vonMangoldt_le_log (n:=2)).trans (by simpa using h2)
    · have e : Λ 4 = Λ 2 := by
        simpa using (ArithmeticFunction.vonMangoldt_apply_pow (n:=2) (k:=2) (by norm_num))
      rw [e]; exact (ArithmeticFunction.vonMangoldt_le_log (n:=2)).trans (by simpa using h2)
  all_goals
    have hn0 : 0 < (n : ℝ) := by
      have hn0 : n ≠ 0 := by intro e; subst n; simp at h0
      exact_mod_cast Nat.pos_of_ne_zero hn0
    first
    | have ht := Real.log_le_log hn0 (show (n:ℝ) ≤ (2:ℝ)^3 by norm_num; exact_mod_cast h8)
      rw [Real.log_pow] at ht; norm_num at ht
      linarith only [ht,h2,ArithmeticFunction.vonMangoldt_le_log (n:=n)]
    | have ht := Real.log_le_log hn0 (show (n:ℝ) ≤ (2:ℝ)^4 by norm_num; exact_mod_cast h16)
      rw [Real.log_pow] at ht; norm_num at ht
      linarith only [ht,h2,ArithmeticFunction.vonMangoldt_le_log (n:=n)]
    | have ht := Real.log_le_log hn0 (show (n:ℝ) ≤ (2:ℝ)^5 by norm_num; exact_mod_cast hn)
      rw [Real.log_pow] at ht; norm_num at ht
      linarith only [ht,h2,ArithmeticFunction.vonMangoldt_le_log (n:=n)]

set_option maxHeartbeats 3000000 in
-- Allow the kernel to check the full polynomial or finite rational identity below.
private theorem head_bound :
    ∑ n ∈ Finset.range 33, Λ n * |weight n| ≤ 48 := by
  calc
    _ ≤ ∑ n ∈ Finset.range 33, headCap n * |weight n| := by
      apply Finset.sum_le_sum; intro n hn
      exact mul_le_mul_of_nonneg_right (lambda_le_cap (by have := Finset.mem_range.mp hn; omega)) (abs_nonneg _)
    _ ≤ 48 := by norm_num [Finset.sum_range_succ, weight, six, headCap]

/-- The same phase multiplies all six prime-power coefficients. -/
theorem signed_euler_bound (t : ℝ) :
    -49 ≤ six (fun s => (logDeriv riemannZeta (line s t)).re) := by
  let F := fun n : ℕ => Λ n * weight n * (angle n t).re
  have he := six_hasSum (f:=fun s n => coeff s n * (angle n t).re) (fun s hs => euler_hasSum t hs)
  have hf : HasSum F (-six (fun s => (logDeriv riemannZeta (line s t)).re)) := by
    convert he using 1
    · funext n; dsimp [F, weight, six, coeff]; ring
    · dsimp [six]; ring
  have hdom (n : ℕ) : F n ≤ Λ n * |weight n| := by
    have hnorm : ‖angle n t‖ = 1 := by
      rw [angle,Complex.norm_exp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
        zero_mul, mul_zero, sub_zero, Real.exp_zero]
    have ha : |(angle n t).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hnorm
    calc
      F n ≤ |F n| := le_abs_self _
      _ = Λ n * |weight n| * |(angle n t).re| := by
        dsimp [F]; rw [abs_mul,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ Λ n * |weight n| := mul_le_of_le_one_right
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _)) ha
  have htail (k : ℕ) : F (k+33) ≤ 201 * coeff 3 (k+33) := (hdom _).trans (by
    have h := mul_le_mul_of_nonneg_left (weight_tail (n:=k+33) (by omega)) (ArithmeticFunction.vonMangoldt_nonneg (n:=k+33))
    exact h.trans_eq (by unfold coeff; ring))
  have ht := ((summable_nat_add_iff 33).2 hf.summable).tsum_le_tsum htail
    (((summable_nat_add_iff 33).2 (coeff_summable (s:=3) (by decide))).mul_left 201)
  rw [tsum_mul_left] at ht
  have h32 : Real.log 32 ≤ 5*(694/1000) := by
    have h := Real.log_pow (2:ℝ) 5
    norm_num at h
    linarith only [h,Real.log_two_lt_d9]
  have hb := coeff_tail_le (s:=3) (X:=32) (by decide) (by decide)
  norm_num at hb
  have hhead := (Finset.sum_le_sum (s:=Finset.range 33) (fun n _ => hdom n)).trans head_bound
  have H := hf.summable.sum_add_tsum_nat_add 33
  rw [hf.tsum_eq] at H
  linarith only [hhead,ht,hb,h32,H]

end RiemannResearch.Analysis.SixLineGap
