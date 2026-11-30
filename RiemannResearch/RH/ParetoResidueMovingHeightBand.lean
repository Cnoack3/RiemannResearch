/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoResidueFrequencyKernel
import RiemannResearch.RH.ParetoResidueCriticalGramRate
import RiemannResearch.RH.ParetoResidueMicroscopicGram
import RiemannResearch.RH.CriticalMellinCellAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective logarithmic bandwidth of the auxiliary residue Mellin kernel

Splitting the first-period cells at a physical height removes the growing
height factor from the error when both ordinates are comparable to the split.
The retained sum has cell bases from M+1 through M+J. See
Infinite_DPP_and_Sine_Limits_20261109.md, Section 6, for the continuous
band and the deterministic moving-center sine limit.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.ResidueMellin
open SpectralObstruction
open MellinFrequency (criticalPoint)

private theorem norm_cell_base (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private theorem cellSlope_endpoint_le (s : ℂ) (hs : 0 ≤ s.re) (n : ℕ) :
    ‖cellSlope s n‖ ≤ 2 * ((n : ℝ) + 1) := by
  let y : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have hy : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  have hp : ‖(y : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hy), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy (neg_nonpos.mpr hs)
  have hd : ‖1 - (y : ℂ) ^ (-s)‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) ((y : ℂ) ^ (-s))
    rw [norm_one] at h
    linarith only [h, hp]
  rw [cellSlope, norm_mul, norm_cell_base, mul_comm 2]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

private theorem firstCrossTerm_endpoint_le (t u : ℝ) (n : ℕ) :
    ‖firstCrossTerm t u n‖ ≤ 8 * ((n : ℝ) + 1) := by
  let x : ℝ := (n : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : 1 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hc : ‖1 + 1 / ((n : ℂ) + 1)‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) (1 / ((n : ℂ) + 1))
    rw [norm_one, norm_div, norm_one, norm_cell_base] at h
    have hi : 1 / x ≤ 1 := (div_le_one hx).mpr hx1
    change ‖1 + 1 / ((n : ℂ) + 1)‖ ≤ 1 + 1 / x at h
    linarith only [h, hi]
  have hs (v : ℝ) : ‖cellSlope (criticalPoint v) n‖ ≤ 2 * x :=
    cellSlope_endpoint_le _ (by simp) n
  rw [firstCrossTerm_eq, criticalCross_term_eq, norm_div, norm_mul, powerPhase_norm,
    one_mul, norm_cell_base, crossSlope, norm_mul, norm_mul, norm_star]
  apply (div_le_iff₀ hx).mpr
  calc
    _ ≤ (2 * (2 * x)) * (2 * x) :=
      mul_le_mul (mul_le_mul hc (hs t) (norm_nonneg _) (by norm_num)) (hs u)
        (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [x]; ring

private theorem reciprocal_sq_tail_le (M J : ℕ) (hM : 0 < M) :
    (∑ j ∈ Finset.range J, 1 / ((j : ℝ) + M + 1)^2) ≤ 1 / (M : ℝ) := by
  let f (j : ℕ) : ℝ := 1 / ((j : ℝ) + M)
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hstep (j : ℕ) : 1 / ((j : ℝ) + M + 1)^2 ≤ f j - f (j + 1) := by
    let x := (j : ℝ) + M
    have hx : 0 < x := by dsimp [x]; positivity
    have hy : 0 < x + 1 := by linarith only [hx]
    have hf : f (j + 1) = 1 / (x + 1) := by
      dsimp [f, x]
      push_cast
      ring
    rw [hf]
    change 1 / (x + 1)^2 ≤ 1 / x - 1 / (x + 1)
    calc
      _ ≤ 1 / (x * (x + 1)) :=
        one_div_le_one_div_of_le (mul_pos hx hy) (by nlinarith only [hy])
      _ = _ := by field_simp [hx.ne', hy.ne']; ring
  have ht : (∑ j ∈ Finset.range J, (f j - f (j + 1))) = f 0 - f J := by
    simpa only [neg_sub_neg] using Finset.sum_range_sub (fun j => -f j) J
  calc
    _ ≤ ∑ j ∈ Finset.range J, (f j - f (j + 1)) := Finset.sum_le_sum fun j _ => hstep j
    _ = f 0 - f J := ht
    _ ≤ 1 / (M : ℝ) := by
      have h : 0 ≤ f J := by dsimp [f]; positivity
      simpa [f] using sub_le_self (f 0) h

/-- Exact signed split into the progression error, the low cells and the
remaining cellwise errors against the high harmonic phase sum. -/
theorem classCrossSum_band_decomposition (t u : ℝ) (M J : ℕ) :
    let a := criticalPoint t * star (criticalPoint u)
    let W (n : ℕ) := powerPhase (t-u) n / ((n : ℂ) + 1)
    classCrossSum t u (M+J) - a * (∑ j ∈ Finset.range J, W (j+M)) =
      (classCrossSum t u (M+J) - ∑ n ∈ Finset.range (M+J), firstCrossTerm t u n) +
      (∑ n ∈ Finset.range M, firstCrossTerm t u n) +
      ∑ j ∈ Finset.range J, (firstCrossTerm t u (j+M) - a * W (j+M)) := by
  dsimp only
  have hsplit : (∑ n ∈ Finset.range (M+J), firstCrossTerm t u n) =
      (∑ n ∈ Finset.range M, firstCrossTerm t u n) +
        ∑ j ∈ Finset.range J, firstCrossTerm t u (j+M) := by
    simpa only [Nat.add_comm] using Finset.sum_range_add (firstCrossTerm t u) M J
  rw [hsplit, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- The complete residue kernel differs from the retained harmonic window by
a bound independent of its upper endpoint. At ordinates comparable to M the
entire right-hand side is bounded independently of M as well. -/
theorem classFrequencyKernel_cutoff_band_le (t u : ℝ) (M J : ℕ) (hM : 0 < M) :
    ‖classFrequencyKernel (M+J) t u -
      ∑ j ∈ Finset.range J, powerPhase (t-u) (j+M) / (((j+M : ℕ) : ℂ) + 1)‖ ≤
      2 * (1 + criticalTailMass)^2 +
      8 * (M : ℝ)^2 / (‖criticalPoint t‖ * ‖criticalPoint u‖) +
      (1 + ‖criticalPoint t + 1‖ + ‖criticalPoint u + 1‖) / (M : ℝ) := by
  let a := criticalPoint t * star (criticalPoint u)
  let B := 1 + ‖criticalPoint t + 1‖ + ‖criticalPoint u + 1‖
  let W (n : ℕ) := powerPhase (t-u) n / ((n : ℂ) + 1)
  let band := ∑ j ∈ Finset.range J, W (j+M)
  have ha : a ≠ 0 := mul_ne_zero (MellinFrequency.criticalPoint_ne_zero t)
    (by simp [MellinFrequency.criticalPoint_ne_zero])
  have hn : ‖a‖ = ‖criticalPoint t‖ * ‖criticalPoint u‖ := by simp [a]
  have hhead : ‖∑ n ∈ Finset.range M, firstCrossTerm t u n‖ ≤ 8 * (M : ℝ)^2 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ Finset.range M, 8 * (M : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn'
        have hnM : n + 1 ≤ M := Finset.mem_range.mp hn'
        have hbase : (n : ℝ) + 1 ≤ M := by exact_mod_cast hnM
        exact (firstCrossTerm_endpoint_le t u n).trans
          (mul_le_mul_of_nonneg_left hbase (by norm_num))
      _ = _ := by simp; ring
  have herr (n : ℕ) : ‖firstCrossTerm t u n - a * W n‖ ≤ ‖a‖ * B / ((n : ℝ) + 1)^2 := by
    have he : firstCrossTerm t u n - a * W n =
        powerPhase (t-u) n * (crossSlope t u n - a) / ((n : ℂ) + 1) := by
      rw [firstCrossTerm_eq, criticalCross_term_eq]
      dsimp only [W]
      ring
    rw [he, norm_div, norm_mul, powerPhase_norm, one_mul, norm_cell_base]
    have h := crossSlope_sub_le t u n
    rw [← hn] at h
    exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n : ℝ) + 1)).trans_eq
      (by dsimp only [B]; rw [div_div, pow_two])
  have htail : ‖∑ j ∈ Finset.range J, (firstCrossTerm t u (j+M) - a * W (j+M))‖ ≤
      ‖a‖ * B / (M : ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range J, (‖a‖ * B) * (1 / ((j : ℝ) + M + 1)^2) := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [Nat.cast_add, mul_one_div] using herr (j+M)
      _ = (‖a‖ * B) * ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + M + 1)^2 := by
        rw [Finset.mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (reciprocal_sq_tail_le M J hM)
        (by dsimp [B]; positivity)).trans_eq (by ring)
  have hgroup := classCrossSum_firstPeriod_bound t u (M+J)
  have hgroup' : ‖classCrossSum t u (M+J) - ∑ n ∈ Finset.range (M+J), firstCrossTerm t u n‖ ≤
      ‖a‖ * (2 * (1 + criticalTailMass)^2) := hgroup.trans_eq (by rw [hn]; ring)
  have ht : ‖classCrossSum t u (M+J) - a * band‖ ≤
      ‖a‖ * (2 * (1 + criticalTailMass)^2) + 8 * (M : ℝ)^2 + ‖a‖ * B / (M : ℝ) := by
    rw [show classCrossSum t u (M+J) - a * band = _ from classCrossSum_band_decomposition t u M J]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hgroup' hhead)) htail)
  rw [classFrequencyKernel_eq_crossSum, ← hn]
  change ‖classCrossSum t u (M+J) / a - band‖ ≤ _
  rw [show classCrossSum t u (M+J) / a - band =
    (classCrossSum t u (M+J) - a * band) / a by field_simp [ha], norm_div]
  exact (div_le_div_of_nonneg_right ht (norm_nonneg a)).trans_eq (by
    dsimp only [B]
    have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp [norm_ne_zero_iff.mpr ha, hm])

private theorem logPhaseKernel_double_split (w : ℝ) :
    (2 : ℂ) * logPhaseKernel (2*w) - logPhaseKernel w =
      Complex.exp (-(w : ℂ) * Complex.I) * logPhaseKernel w := by
  by_cases hw : w = 0
  · subst w
    norm_num
  let z := (w : ℂ) * Complex.I
  let e := Complex.exp (-(w : ℂ) * Complex.I)
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero
  have h := mul_logPhaseKernel w
  change z * logPhaseKernel w = 1 - e at h
  have hexp : Complex.exp (-(((2*w : ℝ) : ℂ)) * Complex.I) = e * e := by
    dsimp only [e]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hh : z * (2 * logPhaseKernel (2*w)) = 1 - e * e := by
    rw [← hexp]
    convert mul_logPhaseKernel (2*w) using 1
    dsimp only [z]
    push_cast
    ring
  apply mul_left_cancel₀ hz
  change z * (2 * logPhaseKernel (2*w) - logPhaseKernel w) = z * (e * logPhaseKernel w)
  rw [mul_sub, hh, h, show z * (e * logPhaseKernel w) = e * (z * logPhaseKernel w) by ring, h]
  ring

private theorem harmonic_square_band_le (v : ℝ) (M : ℕ) :
    let l := Real.log ((M : ℝ) + 1)
    let w := v * l
    ‖(∑ j ∈ Finset.range (M*(M+1)), powerPhase v (j+M) / (((j+M : ℕ) : ℂ) + 1)) -
      (l : ℂ) * (Complex.exp (-(w : ℂ) * Complex.I) * logPhaseKernel w)‖ ≤
      2 * (1 + reciprocalSquareMass * ‖(v : ℂ) * Complex.I + 1‖) := by
  let l := Real.log ((M : ℝ) + 1)
  let w := v*l
  let J := M*(M+1)
  let N := M+J
  let P (n : ℕ) := ((n : ℂ) + 1) ^ (-1 - (v : ℂ)*Complex.I)
  let S (R : ℕ) := ∑ n ∈ Finset.range R, P n
  let D := 1 + reciprocalSquareMass * ‖(v : ℂ)*Complex.I + 1‖
  have hbase : ((N : ℝ) + 1) = ((M : ℝ) + 1)^2 := by dsimp [N, J]; push_cast; ring
  have hlog : Real.log ((N : ℝ) + 1) = 2*l := by rw [hbase, Real.log_pow]; norm_num [l]
  have hv : v*(2*l) = 2*w := by dsimp [w]; ring
  have hhigh : ‖S N - (((2*l : ℝ) : ℂ)) * logPhaseKernel (2*w)‖ ≤ D := by
    simpa only [S, P, D, hlog, hv] using harmonicPhaseSum_sub_logPhaseKernel_le v N
  have hlow : ‖S M - (l : ℂ) * logPhaseKernel w‖ ≤ D := harmonicPhaseSum_sub_logPhaseKernel_le v M
  have hsplit : S N = S M + ∑ j ∈ Finset.range J, P (j+M) := by
    dsimp only [S, N]
    simpa only [Nat.add_comm] using Finset.sum_range_add P M J
  have htarget : (l : ℂ) * (Complex.exp (-(w : ℂ)*Complex.I) * logPhaseKernel w) =
      (((2*l : ℝ) : ℂ)) * logPhaseKernel (2*w) - (l : ℂ) * logPhaseKernel w := by
    rw [← logPhaseKernel_double_split]
    push_cast
    ring
  change ‖(∑ j ∈ Finset.range J, powerPhase v (j+M) / (((j+M : ℕ) : ℂ) + 1)) -
      (l : ℂ) * (Complex.exp (-(w : ℂ)*Complex.I) * logPhaseKernel w)‖ ≤ 2*D
  simp_rw [← powerPhase_div]
  change ‖(∑ j ∈ Finset.range J, P (j+M)) - _‖ ≤ _
  rw [show (∑ j ∈ Finset.range J, P (j+M)) = S N - S M by rw [hsplit]; ring, htarget]
  rw [show S N - S M - ((((2*l : ℝ) : ℂ)) * logPhaseKernel (2*w) - (l : ℂ) * logPhaseKernel w) =
      (S N - (((2*l : ℝ) : ℂ)) * logPhaseKernel (2*w)) - (S M - (l : ℂ) * logPhaseKernel w) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add hhigh hlow).trans_eq (by ring))

/-- At period (M+1)^2 the retained band has logarithmic width log(M+1).
This estimate includes the phase of the band starting at log(M+1). -/
theorem classFrequencyKernel_squarePeriod_sine_le (t u : ℝ) (M : ℕ) (hM : 0 < M) :
    let l := Real.log ((M : ℝ) + 1)
    let w := (t-u)*l
    ‖classFrequencyKernel (M + M*(M+1)) t u -
      (l : ℂ) * (Complex.exp (-(w : ℂ)*Complex.I) * logPhaseKernel w)‖ ≤
      2 * (1 + criticalTailMass)^2 +
      8 * (M : ℝ)^2 / (‖criticalPoint t‖ * ‖criticalPoint u‖) +
      (1 + ‖criticalPoint t + 1‖ + ‖criticalPoint u + 1‖) / (M : ℝ) +
      2 * (1 + reciprocalSquareMass * ‖((t-u : ℝ) : ℂ)*Complex.I + 1‖) := by
  let band := ∑ j ∈ Finset.range (M*(M+1)),
    powerPhase (t-u) (j+M) / (((j+M : ℕ) : ℂ) + 1)
  let l := Real.log ((M : ℝ) + 1)
  let w := (t-u)*l
  let target := (l : ℂ) * (Complex.exp (-(w : ℂ)*Complex.I) * logPhaseKernel w)
  change ‖classFrequencyKernel (M + M*(M+1)) t u - target‖ ≤ _
  rw [show classFrequencyKernel (M + M*(M+1)) t u - target =
      (classFrequencyKernel (M + M*(M+1)) t u - band) + (band-target) by ring]
  exact (norm_add_le _ _).trans (add_le_add
    (classFrequencyKernel_cutoff_band_le t u M (M*(M+1)) hM)
    (harmonic_square_band_le (t-u) M))

end RiemannResearch.RH.Pareto.ResidueMellin
