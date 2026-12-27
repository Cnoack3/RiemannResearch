/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPartialSums
import RiemannResearch.Analysis.QuadraticSelbergSampling
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Signed cancellation over primes implies holomorphic continuation

A power saving for a signed sum over primes suffices. The coefficients at
proper prime powers are kept in the exact difference, then estimated using
their absolute summability with exponent three quarters. The sample weight
can be any bounded real function, without continuity or a pointwise decay
assumption.
-/

noncomputable section
open Filter ArithmeticFunction Asymptotics
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open PurePrimeFactorialHeads

/-- The signed prime sum includes the endpoint and excludes all proper powers. -/
def signedPrimeSum (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p * a p

/-- The exact difference is supported on proper prime powers. -/
theorem signedPrimeSum_difference (a : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, vonMangoldt n * a n) - signedPrimeSum a N =
      ∑ n ∈ Finset.Icc 1 N, if n.Prime then 0 else vonMangoldt n * a n := by
  rw [signedPrimeSum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : n.Prime
  · simp [h, vonMangoldt_apply_prime h]
  · simp [h]

theorem signedPrimeSum_error (a : ℕ → ℝ) {B : ℝ} (hb : ∀ n, |a n| ≤ B) (N : ℕ) :
    |(∑ n ∈ Finset.Icc 1 N, vonMangoldt n * a n) - signedPrimeSum a N| ≤
      (B * ∑' n, nonprimeWeight (3 / 4) n) * (N : ℝ) ^ (3 / 4 : ℝ) := by
  let u : ℝ := 3 / 4
  have hu : 1 / 2 < u := by unfold u; norm_num
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hw := summable_nonprimeWeight hu
  rw [signedPrimeSum_difference]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (B * nonprimeWeight u n) * (N : ℝ) ^ u := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hn
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hpos
      by_cases h : n.Prime
      · simp [nonprimeWeight, h]
      rw [if_neg h, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
      calc
        _ ≤ vonMangoldt n * B := mul_le_mul_of_nonneg_left (hb n) vonMangoldt_nonneg
        _ = B * nonprimeWeight u n * (n : ℝ) ^ u := by
          rw [nonprimeWeight, if_neg h, mul_assoc, mul_assoc, ← Real.rpow_add hn',
            neg_add_cancel, Real.rpow_zero, mul_one, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hn'.le (by exact_mod_cast hle) (by norm_num [u] : 0 ≤ u))
          (mul_nonneg hB (nonprimeWeight_nonneg _ _))
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ (fun _ _ => nonprimeWeight_nonneg _ _)) hB)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Cancellations at different primes are allowed before taking the absolute
value. The result concerns an analytic extension of the original series. -/
theorem signed_sample_continuation (g : ℝ → ℝ) {B C r : ℝ} (hb : ∀ t, |g t| ≤ B)
    (hc : 0 < C) (hr : r < 1)
    (hp : ∀ᶠ N : ℕ in atTop,
      |signedPrimeSum (fun p => g (Real.log p)) N| ≤ C * (N : ℝ) ^ r) :
    ∃ d : ℝ, 0 < d ∧ ∃ D : ℂ → ℂ, (∀ z : ℂ, -d < z.re → AnalyticAt ℂ D z) ∧
      ∀ z : ℂ, 0 < z.re → D z = sampleDirichlet g z := by
  let f (n : ℕ) : ℂ := (vonMangoldt n : ℂ) * (g (Real.log n) : ℂ)
  let a (n : ℕ) := g (Real.log n)
  let u : ℝ := max r (3 / 4)
  have hu : 0 ≤ u := le_trans (by norm_num) (le_max_right _ (3 / 4 : ℝ))
  have hu' : u < 1 := max_lt hr (by norm_num)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have ha : ∀ z : ℂ, 0 < z.re → LSeriesSummable f (1 + z) := by
    intro z hz
    have hz' : 1 < (1 + z).re := by rw [Complex.add_re, Complex.one_re]; linarith
    refine LSeriesSummable.of_re_le_re (f := f) (s := (((1 + z).re : ℝ) : ℂ))
      (s' := 1 + z) le_rfl ?_
    refine sampleDirichlet_summable g hb (C := B + 1) (δ := 0) (by linarith only [hB]) ?_
      (σ := (1 + z).re) (by linarith only [hz']) (by linarith only [hz'])
    exact Eventually.of_forall fun p _ => by
      rw [Real.rpow_zero, div_one]
      exact (hb _).trans (le_add_of_nonneg_right zero_le_one)
  have hO : (fun N => ∑ n ∈ Finset.Icc 1 N, f n) =O[atTop] fun N => (N : ℝ) ^ u := by
    let D := B * ∑' n, nonprimeWeight (3 / 4) n
    have hd : 0 ≤ D := mul_nonneg hB (tsum_nonneg fun _ => nonprimeWeight_nonneg _ _)
    refine isBigO_iff.mpr ⟨D + C, ?_⟩
    filter_upwards [hp, eventually_ge_atTop (1 : ℕ)] with N hN hpos
    have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hpos
    have he : (∑ n ∈ Finset.Icc 1 N, f n) =
        (((∑ n ∈ Finset.Icc 1 N, vonMangoldt n * a n) : ℝ) : ℂ) := by
      simp only [f, a, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [he, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), add_mul]
    have htr (x y : ℝ) : |x| ≤ |x - y| + |y| := by
      simpa only [sub_add_cancel] using abs_add_le (x - y) y
    apply (htr _ (signedPrimeSum a N)).trans
    exact add_le_add
      ((signedPrimeSum_error a (fun n => hb _) N).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (le_max_right _ _)) hd))
      (hN.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (le_max_left _ _)) hc.le))
  obtain ⟨D,hD,he⟩ := signed_abel_continuation f hu hu' ha hO
  exact ⟨1 - u, sub_pos.mpr hu', D, fun z hz => hD z (by linarith), fun z hz => (he z hz).symm⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.signedPrimeSum_difference' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedPrimeSum_difference

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.signedPrimeSum_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedPrimeSum_error

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.signed_sample_continuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_sample_continuation

end RiemannResearch.Analysis.QuadraticSelbergWindow
