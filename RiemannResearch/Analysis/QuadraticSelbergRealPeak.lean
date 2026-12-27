/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.RH.DigammaAsymptotic
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Bounds on the real prime reading and the vertical line through two

The real Dirichlet series has nonnegative coefficients. At an even
integer its archimedean term reduces to a harmonic number plus explicit
corrections. At two, the nonnegative zero sum bounds the absolute
majorant of the whole vertical line.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private abbrev mangoldtCoeff (n : ℕ) : ℂ := Λ n

private theorem real_line_series {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n => ‖LSeries.term mangoldtCoeff (σ : ℂ) n‖)
      (LSeries mangoldtCoeff (σ : ℂ)).re := by
  have hs : LSeriesSummable mangoldtCoeff (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ
  have he : (σ : ℂ) ≠ 0 := by exact_mod_cast (show σ ≠ 0 by linarith)
  refine (Complex.hasSum_re hs.hasSum).congr_fun ?_
  intro n
  have hp : 0 ≤ (Λ n : ℝ) / (n : ℝ) ^ σ :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have ht : LSeries.term mangoldtCoeff (σ : ℂ) n =
      (((Λ n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [LSeries.term_of_ne_zero' he, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n) σ, Complex.ofReal_natCast]
  rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, Complex.ofReal_re]

private theorem even_arch (k : ℕ) :
    (Lfn ((2 * ((k : ℝ) + 1) : ℝ) : ℂ)).re =
      -Real.log Real.pi / 2 + 1 / 2 *
        ((_root_.harmonic k : ℝ) - Real.eulerMascheroniConstant) +
      1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1) - 1) := by
  have hs : 0 < ((2 * ((k : ℝ) + 1) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  conv => rhs; rw [← Complex.ofReal_re (-Real.log Real.pi / 2 + 1 / 2 *
        ((_root_.harmonic k : ℝ) - Real.eulerMascheroniConstant) +
      1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1) - 1))]
  rw [Lfn_eq_digamma hs]
  push_cast
  rw [show (2 : ℂ) * ((k : ℂ) + 1) / 2 = k + 1 by ring,
    RiemannResearch.RH.DigammaAsymptotic.digamma_nat_add_one, neg_add_eq_sub]

/-- Use the two-term Bernoulli estimate already at n = 2. -/
theorem arch_lower_bound :
    43 / 25 ≤ Real.log Real.pi + Real.eulerMascheroniConstant := by
  have h := (RiemannResearch.RH.DigammaAsymptotic.harmonic_bernoulli_bounds 2
    (by norm_num)).2
  norm_num [_root_.harmonic, Finset.sum_range_succ] at h
  linarith only [h, Real.log_two_lt_d9, ActualZeroReciprocalConstant.log_pi_lower]

private theorem prime_real_offset (n : ℕ) (hn : 3 ≤ n) (c : ℝ)
    (hc : 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ) - 1) + c / 2 ≤ 43 / 50) :
    PrimeMultiplicity.prime (2 * (n : ℝ) - 1 / 2) 0 ≤
      (2 * (n : ℝ) - 1 / 2) * ((_root_.harmonic (n - 1) : ℝ) - c) / 2 := by
  have he : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : PrimeMultiplicity.point (2 * (n : ℝ) - 1 / 2) 0 =
      ((2 * (n : ℝ) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [PrimeMultiplicity.point]
  have ha := even_arch (n - 1)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel] at ha
  have hm : 0 ≤ (LSeries mangoldtCoeff ((2 * (n : ℝ) : ℝ) : ℂ)).re := by
    rw [← (real_line_series (by linarith : 1 < 2 * (n : ℝ))).tsum_eq]
    exact tsum_nonneg fun _ => norm_nonneg _
  rw [PrimeMultiplicity.prime, hp, Complex.sub_re, ha,
    mul_div_assoc _ ((_root_.harmonic (n - 1) : ℝ) - c) 2]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  change _ - (LSeries mangoldtCoeff ((2 * (n : ℝ) : ℝ) : ℂ)).re ≤ _
  linarith only [arch_lower_bound, hm, hc]

/-- The real reading at an even integer, with both rational terms. -/
theorem prime_real_bound (n : ℕ) (hn : 3 ≤ n) :
    PrimeMultiplicity.prime (2 * (n : ℝ) - 1 / 2) 0 ≤
      (2 * (n : ℝ) - 1 / 2) * (_root_.harmonic (n - 1) : ℝ) / 2 := by
  rw [← sub_zero (_root_.harmonic (n - 1) : ℝ)]
  apply prime_real_offset n hn
  have he : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6)
    (by linarith : 6 ≤ 2 * (n : ℝ))
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5)
    (by linarith : 5 ≤ 2 * (n : ℝ) - 1)
  linarith only [h₁, h₂]

/-- Starting with n = 17 we can retain an offset of 8/5 in the harmonic sum. -/
theorem prime_real_shifted (n : ℕ) (hn : 17 ≤ n) :
    PrimeMultiplicity.prime (2 * (n : ℝ) - 1 / 2) 0 ≤
      (2 * (n : ℝ) - 1 / 2) * ((_root_.harmonic (n - 1) : ℝ) - 8 / 5) / 2 := by
  apply prime_real_offset n (by omega)
  have he : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 34)
    (by linarith : 34 ≤ 2 * (n : ℝ))
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 33)
    (by linarith : 33 ≤ 2 * (n : ℝ) - 1)
  linarith only [h₁, h₂]

/-- Uniform bound for the negative real part of the von Mangoldt series on Re s = 2. -/
theorem von_line_sharp (rh : RiemannHypothesis) (y : ℝ) :
    -(LSeries (fun n => (Λ n : ℂ)) (PrimeMultiplicity.point (3 / 2) y)).re ≤ 16 / 25 := by
  have hzero : 0 ≤ PrimeMultiplicity.prime (3 / 2) 0 := by
    rw [← (PrimeMultiplicity.prime_sum rh (by norm_num : (1 : ℝ) / 2 < 3 / 2) 0).tsum_eq]
    exact tsum_nonneg fun _ => by unfold PrimeMultiplicity.kernel; positivity
  have hp : PrimeMultiplicity.point (3 / 2) 0 = ((2 : ℝ) : ℂ) := by
    apply Complex.ext <;> norm_num [PrimeMultiplicity.point]
  rw [PrimeMultiplicity.prime, hp, Complex.sub_re] at hzero
  have ha := even_arch 0
  norm_num at ha
  have hr : (LSeries mangoldtCoeff ((2 : ℝ) : ℂ)).re ≤ 16 / 25 := by
    change 0 ≤ 3 / 2 * ((Lfn ((2 : ℝ) : ℂ)).re -
      (LSeries mangoldtCoeff ((2 : ℝ) : ℂ)).re) at hzero
    norm_num at hzero ⊢
    linarith only [arch_lower_bound, hzero, ha]
  let s := PrimeMultiplicity.point (3 / 2) y
  have hn (n : ℕ) : ‖LSeries.term mangoldtCoeff s n‖ =
      ‖LSeries.term mangoldtCoeff ((2 : ℝ) : ℂ) n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq,
      show s.re = (2 : ℝ) by norm_num [s, PrimeMultiplicity.point], Complex.ofReal_re]
  have hs : HasSum (fun n => ‖LSeries.term mangoldtCoeff s n‖)
      (LSeries mangoldtCoeff ((2 : ℝ) : ℂ)).re := by
    simp_rw [hn]
    exact real_line_series (by norm_num)
  exact ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans
    ((norm_tsum_le_tsum_norm hs.summable).trans (hs.tsum_eq.le.trans hr))

theorem von_line_bound (rh : RiemannHypothesis) (y : ℝ) :
    -(LSeries (fun n => (Λ n : ℂ)) (PrimeMultiplicity.point (3 / 2) y)).re ≤ 3 / 4 :=
  (von_line_sharp rh y).trans (by norm_num)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.arch_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arch_lower_bound

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.prime_real_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_real_bound

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.prime_real_shifted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_real_shifted

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.von_line_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms von_line_sharp

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.von_line_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms von_line_bound

end RiemannResearch.Analysis.QuadraticSelbergWindow
