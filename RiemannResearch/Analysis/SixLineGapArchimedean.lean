/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SixLineGapWeights
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.ExplicitFormula.ZeroFree
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.StirlingVert
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The gamma and elementary factors of the six-line zero detector

The digamma recurrence reduces all six lines to one common digamma value.
The remaining rational function is nonnegative from height eighteen. -/

noncomputable section
open Complex Zeta23.XiPrime
open scoped BigOperators
namespace RiemannResearch.Analysis.SixLineGap

private def base (t : ℝ) : ℂ := 1/2 + I * ((t/2 : ℝ) : ℂ)
private def pole (k : ℕ) (t : ℝ) : ℝ := (k:ℝ)/((k:ℝ)^2+t^2)
private def common (t : ℝ) : ℝ := ((Complex.digamma (base t)).re - Real.log Real.pi)/2

private theorem half_shift (k : ℕ) (t : ℝ) :
    line (2*k+1) t / 2 = base t + k := by
  unfold line base; push_cast; ring

private theorem inv_line (k : ℕ) (t : ℝ) : ((1:ℂ) / line k t).re = pole k t := by
  simp only [one_div, Complex.inv_re, Complex.normSq_apply, line_re, line_im, pole, sq]

private theorem arch_line (k : ℕ) (t : ℝ) :
    (Lfn (line (2*k+1) t)).re = common t + (∑ j ∈ Finset.range k, pole (2*j+1) t)
      + pole (2*k+1) t + pole (2*k) t := by
  have h0 : 0 < (base t).re := by norm_num [base]
  have hs : 0 < (line (2*k+1) t).re := by simp; positivity
  have hne (j : ℕ) : line (2*j+1) t ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hinv (j : ℕ) : ((1:ℂ)/(base t+j)).re = 2 * pole (2*j+1) t := by
    rw [←half_shift j t, show (1:ℂ)/(line (2*j+1) t/2) = 2*(1/line (2*j+1) t) by
      field_simp [hne j]]
    rw [Complex.mul_re,inv_line,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num]
    ring
  have hr : line (2*k+1) t - 1 = line (2*k) t := by unfold line; push_cast; ring
  rw [Lfn_eq_digamma hs, hr, half_shift, ZeroFree.digamma_add_nat h0 k]
  have hm (z : ℂ) : ((1/2 : ℂ)*z).re = (1/2 : ℝ)*z.re := by simp [Complex.mul_re]
  have hπ : (-(Real.log Real.pi : ℂ) / 2).re = -Real.log Real.pi / 2 := by
    norm_num [Complex.div_re,Complex.normSq_apply]
  simp only [Complex.add_re, hm, Complex.re_sum, hinv, inv_line, ←Finset.mul_sum, common, hπ]
  ring

private def correction (x : ℝ) : ℝ :=
  (100) * (1/(1+x)) + (-201) * (2/(4+x)) + (100) * (3/(9+x)) + (5734) * (4/(16+x)) + (301) *
      (5/(25+x)) + (-18990) * (6/(36+x)) + (-5433) * (7/(49+x)) + (26549) * (8/(64+x)) + (13557) *
      (9/(81+x)) + (-17431) * (10/(100+x)) + (-12992) * (11/(121+x)) + (4439) * (12/(144+x)) +
      (4439) * (13/(169+x))

set_option maxHeartbeats 3000000 in
-- Allow the kernel to check the full polynomial or finite rational identity below.
private theorem correction_nonneg {x : ℝ} (hx : 324 ≤ x) : 0 ≤ correction x := by
  let z := x-324
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  have hp (a : ℝ) (ha : 0 ≤ a) : 0 < a+x := by linarith
  have hid : correction x = (2233578702924439005948955084800000 + z *
      (67844375497555439755962645504000 + z * (947364403587674866343496288000 + z *
      (8097847725378252645937952640 + z * (47592853677930566480998928 + z *
      (204427797063656768624992 + z * (662908356115450959362 + z * (1641002657077728748 + z *
      (3073067464758110 + z * (4220371863496 + z * (4000798814 + z * (2330284 + z *
      626)))))))))))) / ((1+x) * (4+x) * (9+x) * (16+x) * (25+x) * (36+x) * (49+x) * (64+x) *
      (81+x) * (100+x) * (121+x) * (144+x) * (169+x)) := by
    unfold correction
    field_simp [(hp 1 (by norm_num)).ne',(hp 4 (by norm_num)).ne',(hp 9 (by norm_num)).ne',(hp 16
        (by norm_num)).ne',(hp 25 (by norm_num)).ne',(hp 36 (by norm_num)).ne',(hp 49 (by
        norm_num)).ne',(hp 64 (by norm_num)).ne',(hp 81 (by norm_num)).ne',(hp 100 (by
        norm_num)).ne',(hp 121 (by norm_num)).ne',(hp 144 (by norm_num)).ne',(hp 169 (by
        norm_num)).ne']
    <;> dsimp only [z]
    <;> ring
  rw [hid]
  have hx0 : 0 ≤ x := by linarith
  positivity

private theorem arch_eq (t : ℝ) :
    six (fun s => (Lfn (line s t)).re) = 100 * common t + correction (t^2) := by
  have H (k : ℕ) := arch_line k t
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  have h4 := H 4
  have h5 := H 5
  have h6 := H 6
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMul, Nat.reduceAdd, zero_add,
    Nat.reducePow] at h1 h2 h3 h4 h5 h6
  dsimp only [six]
  rw [h1,h2,h3,h4,h5,h6]
  simp only [pole, correction, Nat.cast_ofNat]
  norm_num only [Nat.cast_one, Nat.reducePow, one_pow, add_zero, zero_add]
  <;> ring_nf

private theorem log_floor {t : ℝ} (ht : 18 ≤ t) : 21/20 ≤ Real.log (t/(2*Real.pi)) := by
  have hp : 0 < 2*Real.pi := by positivity
  have hh : (2*Real.pi)*Real.exp 1 ≤ (19/20)*t := by
    have pi' : 2*Real.pi ≤ 62832/10000 := by linarith only [Real.pi_lt_d4]
    have e' : Real.exp 1 ≤ 27183/10000 := by linarith only [Real.exp_one_lt_d9]
    have he := mul_le_mul pi' e' (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 62832/10000)
    linarith
  have ht' : 0 < t := by linarith
  have hrat : (2*Real.pi)*Real.exp 1 /t ≤ 19/20 := (div_le_iff₀ ht').mpr hh
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hp (Real.exp_pos 1)) ht')
  rw [Real.log_div (mul_pos hp (Real.exp_pos _)).ne' ht'.ne', Real.log_mul hp.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h
  rw [Real.log_div ht'.ne' hp.ne']
  linarith

/-- The explicit gamma contribution strictly exceeds the prime budget at every height from 18. -/
theorem signed_arch_gt (t : ℝ) (ht : 18 ≤ t) :
    49 < six (fun s => (Lfn (line s t)).re) := by
  have ht0 : 0 < t := by linarith
  have hts : 324 ≤ t^2 := by nlinarith [sq_nonneg (t-18)]
  have hτ : 1/2 ≤ |t/2| := by rw [abs_of_pos (by linarith : 0 < t/2)]; linarith
  have h := Zeta23.StirlingVert.re_digamma_stirling' (a:=1/2) (t:=t/2) (by norm_num) (by norm_num) hτ
  rw [abs_of_pos (by linarith : 0 < t/2)] at h
  have hbase : (base t) = ((1/2:ℝ):ℂ) + I * ((t/2:ℝ):ℂ) := by simp [base]
  have herr : 5/(t/2)^2 ≤ (5/81 : ℝ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0<t/2)) (by norm_num : (0:ℝ)<81)).mpr
    nlinarith
  have hl := log_floor ht
  rw [show t/(2*Real.pi) = (t/2)/Real.pi by ring,
    Real.log_div (by linarith : t/2 ≠ 0) Real.pi_ne_zero] at hl
  rw [arch_eq, common, hbase]
  linarith only [(abs_le.mp h).1,herr,hl,correction_nonneg hts]

/-- Logarithmic growth of the gamma contribution with an explicit uniform loss. -/
theorem signed_arch_growth {t : ℝ} (ht : 64 ≤ t) :
    50 * Real.log t - 101 ≤ six (fun s => (Lfn (line s t)).re) := by
  have ht0 : 0 < t := by linarith
  have hts : 4096 ≤ t^2 := by nlinarith [sq_nonneg (t-64)]
  have hτ : 1/2 ≤ |t/2| := by rw [abs_of_pos (by linarith : 0 < t/2)]; linarith
  have h := Zeta23.StirlingVert.re_digamma_stirling' (a:=1/2) (t:=t/2) (by norm_num) (by norm_num) hτ
  rw [abs_of_pos (by linarith : 0 < t/2)] at h
  have hbase : (base t) = ((1/2:ℝ):ℂ) + I * ((t/2:ℝ):ℂ) := by simp [base]
  have he : 5/(t/2)^2 ≤ (1/50 : ℝ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0<t/2)) (by norm_num : (0:ℝ)<50)).mpr
    nlinarith
  have hp : Real.log (2*Real.pi) ≤ 2 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.pi_lt_d4,Real.exp_one_gt_d9,sq_nonneg (Real.exp 1 - 27/10)]
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero] at hp
  rw [Real.log_div ht0.ne' (by norm_num)] at h
  rw [arch_eq,common,hbase]
  linarith only [(abs_le.mp h).1,he,hp,correction_nonneg (by linarith : 324 ≤ t^2)]

end RiemannResearch.Analysis.SixLineGap
