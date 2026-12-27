/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.XiSixPrimeBudget
import RiemannResearch.Analysis.QuadraticSelbergRealPeak
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import RiemannResearch.RH.WeilExplicitFormula.GammaFacts.Series
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A positive-series multiplicity bound on the line Re s = 2

A zero contributes its full order to the Poisson identity centered at
its own ordinate. At this width the prime series converges absolutely.
Keeping the real digamma difference as a series of nonnegative terms
allows the global charge estimate to use the same Poisson identity
again, this time on the real axis.
-/

noncomputable section
open Zeta23 Zeta23.XiPrime
open LiCriterion (NontrivialZero)
open scoped ArithmeticFunction
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open PrimeMultiplicity

private theorem line_digamma (y : ℝ) :
    HasSum (fun n : ℕ => y ^ 2 / (((n : ℝ) + 1) * (4 * ((n : ℝ) + 1) ^ 2 + y ^ 2)))
      ((Complex.digamma (point (3 / 2) y / 2)).re + Real.eulerMascheroniConstant) := by
  let z : ℂ := ⟨0, y / 2⟩
  have hpoint : point (3 / 2) y / 2 = z + 1 := by
    apply Complex.ext <;> norm_num [point, z]
  rw [hpoint]
  by_cases hy : y = 0
  · have hz : z = 0 := by apply Complex.ext <;> simp [z, hy]
    simp [hz, hy, Complex.digamma_one]
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have h := congrArg Complex.im hn
    simp [z] at h
    exact hy (by linarith)
  have hn : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n h
    have hi := congrArg Complex.im h
    simp [z] at hi
    exact hy (by linarith)
  rw [Complex.digamma_apply_add_one _ hn]
  have hs := (DigammaSeries.hasSum_digamma_series hz).mapL Complex.reCLM
  rw [Complex.reCLM_apply, one_div, add_right_comm, Complex.add_re,
    Complex.ofReal_re] at hs
  refine hs.congr_fun ?_
  intro n
  simp only [Complex.reCLM_apply, Complex.sub_re, one_div, Complex.inv_re,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.natCast_re,
    Complex.natCast_im, Complex.one_re, Complex.one_im, z, zero_add, add_zero]
  have h : 0 < (n : ℝ) + 1 := by positivity
  field_simp
  ring

private theorem line_archimedean (y : ℝ) (hy : 62 / 5 < |y|) :
    (Lfn (point (3 / 2) y)).re ≤
      -(21 / 25) +
        ((Complex.digamma (point (3 / 2) y / 2)).re + Real.eulerMascheroniConstant) / 2 := by
  let s := point (3 / 2) y
  have hr : s.re = 2 := by norm_num [s, point]
  have hr' : (s - 1).re = 1 := by norm_num [hr]
  have hsq : 153 < y ^ 2 := by
    nlinarith only [sq_abs y, mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 62 / 5) hy]
  have h1 : (1 / s).re ≤ 13 / 1000 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hr]
    apply (div_le_iff₀ (by nlinarith [mul_self_nonneg s.im, mul_self_nonneg (s - 1).im])).mpr
    rw [show s.im = y from rfl]
    nlinarith only [hsq]
  have h2 : (1 / (s - 1)).re ≤ 7 / 1000 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hr']
    apply (div_le_iff₀ (by nlinarith [mul_self_nonneg s.im, mul_self_nonneg (s - 1).im])).mpr
    rw [Complex.sub_im, Complex.one_im, sub_zero, show s.im = y from rfl]
    nlinarith only [hsq]
  change (Lfn s).re ≤ -(21 / 25) + ((Complex.digamma (s / 2)).re + Real.eulerMascheroniConstant) / 2
  rw [Lfn_eq_digamma (by rw [hr]; norm_num)]
  simp only [Complex.add_re]
  have hmain : (-(Real.log Real.pi : ℂ) / 2).re = -Real.log Real.pi / 2 := by simp
  have hd : ((1 / 2 : ℂ) * Complex.digamma (s / 2)).re =
      (Complex.digamma (s / 2)).re / 2 := by
    rw [one_div, inv_mul_eq_div]
    simp
  rw [hmain, hd]
  linarith only [h1, h2, arch_lower_bound]

theorem multiplicity_sharp (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    ∃ S : ℝ, HasSum (fun n : ℕ =>
      ρ.val.im ^ 2 / (((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)^2 + ρ.val.im ^ 2))) S ∧
      (zeroMult ρ.val : ℝ) - 1 ≤ -(13 / 10) + 3 / 4 * S := by
  refine ⟨_, line_digamma ρ.val.im, ?_⟩
  have hs := prime_sum rh (by norm_num : (1 : ℝ) / 2 < 3 / 2) ρ.val.im
  have hm : (zeroMult ρ.val : ℝ) ≤ prime (3 / 2) ρ.val.im := by
    rw [← hs.tsum_eq]
    have h := hs.summable.le_tsum ρ (fun σ _ =>
      mul_nonneg (Nat.cast_nonneg _) (kernel_nonneg _ _))
    simpa [kernel] using h
  rw [prime, Complex.sub_re] at hm
  have hy : 62 / 5 < |ρ.val.im| := XiSixPrimeBudget.abs_im_gt_62_div_5 ρ
  linarith only [hm, line_archimedean ρ.val.im hy, von_line_sharp rh ρ.val.im]

theorem multiplicity_majorant (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    ∃ S : ℝ, HasSum (fun n : ℕ =>
      ρ.val.im ^ 2 / (((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)^2 + ρ.val.im ^ 2))) S ∧
      (zeroMult ρ.val : ℝ) - 1 ≤ 5 / 4 + 3 / 4 * S := by
  obtain ⟨S, hs, hm⟩ := multiplicity_sharp rh ρ
  exact ⟨S, hs, by linarith only [hm]⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.multiplicity_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiplicity_sharp

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.multiplicity_majorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiplicity_majorant

end RiemannResearch.Analysis.QuadraticSelbergWindow
