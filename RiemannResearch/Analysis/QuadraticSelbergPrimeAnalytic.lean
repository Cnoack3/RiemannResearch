/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.RiemannHypothesisRightHalfStrip
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Analytic remainder of the prime-power transform

Writing the Mellin argument as 1 + z exposes the pole of the
von Mangoldt series at z = 0. The entire factor `riemannZeta₁` gives
the analytic continuation there. RH excludes every other pole on
the open half-plane Re z > −1/2. The Dirichlet series identity itself
is asserted only in the half-plane of absolute convergence.
-/

noncomputable section
open Filter LSeries ArithmeticFunction
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private def regularPrime (s : ℂ) : ℂ :=
  if s = 1 then -logDeriv riemannZeta₁ 1
  else -deriv riemannZeta s / riemannZeta s - 1 / (s - 1)

private theorem regularPrime_one : AnalyticAt ℂ regularPrime 1 := by
  have hv : AnalyticAt ℂ riemannZeta₁ 1 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall differentiable_riemannZeta₁)
  have hf : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 := hv.deriv.div hv (by simp)
  apply hf.neg.congr
  filter_upwards [eventually_nhdsWithin_iff.mp log_deriv_riemannZeta_eq_neg_inv_sub_add]
    with s hs
  by_cases h : s = 1
  · simp [regularPrime, h]
  · rw [regularPrime, if_neg h, neg_div, hs h, one_div, Pi.neg_apply, logDeriv_apply]
    ring

private theorem regularPrime_analytic (rh : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) : AnalyticAt ℂ regularPrime s := by
  by_cases h1 : s = 1
  · exact h1.symm ▸ regularPrime_one
  have hζ : AnalyticAt ℂ riemannZeta s := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [compl_singleton_mem_nhds h1] with t ht
    exact differentiableAt_riemannZeta ht
  have hn : riemannZeta s ≠ 0 := by
    rcases lt_or_ge s.re 1 with h | h
    · exact RiemannResearch.RH.riemannHypothesis_iff_right_half_strip_zero_free.mp rh s hs h
    · exact riemannZeta_ne_zero_of_one_le_re h
  have hf : AnalyticAt ℂ (fun t : ℂ =>
      -deriv riemannZeta t / riemannZeta t - 1 / (t - 1)) s :=
    (hζ.deriv.neg.div hζ hn).sub
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h1))
  apply hf.congr
  filter_upwards [compl_singleton_mem_nhds h1] with t ht
  exact (if_neg (show t ≠ 1 from ht)).symm

/-- The von Mangoldt series is the sum of an analytic function and the
explicit pole of residue one. The remainder is analytic across the
whole imaginary axis under RH. -/
theorem prime_analytic_part (rh : RiemannHypothesis) :
    ∃ R : ℂ → ℂ, (∀ z : ℂ, -(1 : ℝ) / 2 < z.re → AnalyticAt ℂ R z) ∧
    ∀ z : ℂ, 0 < z.re → HasSum
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (1 + z))
      (R z + 1 / z) := by
  refine ⟨fun z => regularPrime (1 + z), ?_, ?_⟩
  · intro z hz
    have hs : 1 / 2 < (1 + z).re := by
      rw [Complex.add_re, Complex.one_re]
      linarith
    exact (regularPrime_analytic rh hs).comp (analyticAt_const.add analyticAt_id)
  · intro z hz
    have hs : 1 < (1 + z).re := by
      rw [Complex.add_re, Complex.one_re]
      exact lt_add_of_pos_right _ hz
    have hs₁ : (1 + z) ≠ 1 := fun e => (ne_of_gt hs) (by rw [e, Complex.one_re])
    have hs₀ : (1 + z) ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs
      norm_num at hs
    let f (n : ℕ) : ℂ := vonMangoldt n
    have h : LSeries f (1 + z) =
        -deriv riemannZeta (1 + z) / riemannZeta (1 + z) :=
      LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have he : (fun n : ℕ => (vonMangoldt n : ℂ) / (n : ℂ) ^ (1 + z)) =
        term f (1 + z) := by
      funext n
      rw [term_of_ne_zero' hs₀]
    change HasSum _ (regularPrime (1 + z) + 1 / z)
    rw [he, regularPrime, if_neg hs₁, add_sub_cancel_left, sub_add_cancel, ← h]
    exact (LSeriesSummable_vonMangoldt hs).LSeriesHasSum

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.prime_analytic_part' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_analytic_part

end RiemannResearch.Analysis.QuadraticSelbergWindow
