/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A half-plane of analyticity from power decay at prime samples

The von Mangoldt series is shifted to put the line of absolute convergence
of the untwisted series at zero. On primes the sample estimate gives a gain
of δ in the real part. All higher powers are retained, and their absolute
summability costs only the restriction Re z > -1/2. These estimates require
no hypothesis on the locations of the zeros of the zeta function.
-/

noncomputable section
open Filter ArithmeticFunction
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open PurePrimeFactorialHeads

/-- Shifted Dirichlet series with a real weight on the logarithmic axis. -/
def sampleDirichlet (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  LSeries (fun n => (vonMangoldt n : ℂ) * (g (Real.log n) : ℂ)) (1 + z)

/-- The summand at zero agrees with the zero convention in `LSeries`. -/
theorem sampleDirichlet_eq (g : ℝ → ℝ) (z : ℂ) :
    sampleDirichlet g z =
      ∑' n : ℕ, (vonMangoldt n : ℂ) * (g (Real.log n) : ℂ) / (n : ℂ) ^ (1 + z) := by
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn]

/-- Absolute convergence treats the prime samples and the higher powers
separately. The inequality on the prime samples can have finitely many exceptions. -/
theorem sampleDirichlet_summable (g : ℝ → ℝ) {B C δ : ℝ} (hb : ∀ t, |g t| ≤ B)
    (hc : 0 < C) (hp : ∀ᶠ p : ℕ in atTop, p.Prime → |g (Real.log p)| ≤ C / (p : ℝ) ^ δ)
    {σ : ℝ} (hs : 1 / 2 < σ) (hd : 1 < σ + δ) :
    LSeriesSummable (fun n => (vonMangoldt n : ℂ) * (g (Real.log n) : ℂ)) (σ : ℂ) := by
  let a : ℕ → ℂ := fun n => vonMangoldt n
  have hA : Summable (fun n => ‖LSeries.term a ((σ + δ : ℝ) : ℂ) n‖) :=
    (LSeriesSummable_vonMangoldt (s := ((σ + δ : ℝ) : ℂ)) hd).norm
  refine Summable.of_norm_bounded_eventually
    ((hA.mul_left C).add ((summable_nonprimeWeight hs).mul_left B)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hp, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hvm : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  simp only [LSeries.norm_term_eq, if_neg hpos.ne', Complex.ofReal_re, a, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvm]
  by_cases h : n.Prime
  · apply le_add_of_le_of_nonneg _ (mul_nonneg hB (nonprimeWeight_nonneg _ _))
    calc
      _ ≤ vonMangoldt n * (C / (n : ℝ) ^ δ) / (n : ℝ) ^ σ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hn h) hvm)
          (Real.rpow_nonneg hnr.le _)
      _ = _ := by rw [Real.rpow_add hnr]; ring
  · apply le_add_of_nonneg_of_le (mul_nonneg hc.le
      (div_nonneg hvm (Real.rpow_nonneg hnr.le _)))
    calc
      _ ≤ vonMangoldt n * B / (n : ℝ) ^ σ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _) hvm)
          (Real.rpow_nonneg hnr.le _)
      _ = _ := by rw [nonprimeWeight, if_neg h, Real.rpow_neg hnr.le]; ring

/-- Analytic continuation across the imaginary axis from prime sample decay.
The quarter-width cap leaves the higher powers strictly inside their region
of absolute convergence. -/
theorem sampleDirichlet_analytic (g : ℝ → ℝ) {B C δ : ℝ} (hb : ∀ t, |g t| ≤ B)
    (hc : 0 < C) (_hd : 0 < δ)
    (hp : ∀ᶠ p : ℕ in atTop, p.Prime → |g (Real.log p)| ≤ C / (p : ℝ) ^ δ)
    {z : ℂ} (hz : -(min δ (1 / 4)) < z.re) : AnalyticAt ℂ (sampleDirichlet g) z := by
  let a : ℕ → ℂ := fun n => (vonMangoldt n : ℂ) * (g (Real.log n) : ℂ)
  have hab : LSeries.abscissaOfAbsConv a ≤ ((1 - min δ (1 / 4) : ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro σ hs
    exact sampleDirichlet_summable g hb hc hp (by linarith only [hs, min_le_right δ (1 / 4)])
      (by linarith only [hs, min_le_left δ (1 / 4)])
  have hz' : LSeries.abscissaOfAbsConv a < (1 + z).re :=
    hab.trans_lt (EReal.coe_lt_coe_iff.mpr (by
      simp only [Complex.add_re, Complex.one_re]
      linarith))
  exact (LSeries_analyticOnNhd a (1 + z) hz').comp
    (show AnalyticAt ℂ (fun w : ℂ => 1 + w) z from analyticAt_const.add analyticAt_id)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sampleDirichlet_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleDirichlet_eq

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sampleDirichlet_summable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleDirichlet_summable

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sampleDirichlet_analytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleDirichlet_analytic

end RiemannResearch.Analysis.QuadraticSelbergWindow
