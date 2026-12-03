/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect

/-!
# Four reciprocal contributions from a positive-height off-line zero

The all-sign reciprocal sum bounds an individual conjugation and reflection
orbit. At a positive ordinate, an off-line root occupies four distinct points.
The local estimate gives an absolute obstruction usable before any cofinality
argument in the strict Fejér test.
-/

noncomputable section
open Zeta23
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.Analysis.ActualZeroReciprocalConstant
open ActualZeroHorizontalEnergy
open RiemannResearch.RH.ParetoHorizontalZeroBridge

private def conjugateZero (z : ActualZero) : ActualZero :=
  ⟨starRingEnd ℂ (z : ℂ), by
    obtain ⟨hz, hlo, hhi⟩ := z.property
    refine ⟨?_, by simpa only [Complex.conj_re] using hlo,
      by simpa only [Complex.conj_re] using hhi⟩
    rw [riemannZeta_conj z.property.not_trivial.2, hz, map_zero]⟩

private theorem reciprocal_term_lower (z : ActualZero) :
    1 / (1 + (z : ℂ).im ^ 2) ≤ ordinateInverseSquareTerm z := by
  have hm : (1 : ℝ) ≤ (zeroMult (z : ℂ) : ℝ) := by
    exact_mod_cast zetaSeam.one_le_mult (z : ℂ) z.property
  exact div_le_div_of_nonneg_right hm (by positivity)

/-- A positive-height off-line root must spend at least four ordinate weights
in the global reciprocal sum, irrespective of its analytic multiplicity. -/
theorem four_div_one_add_im_sq_le_of_off_line {ρ : ℂ} (hρ : IsNontrivialZero ρ)
    (hpos : 0 < ρ.im) (hoff : ρ.re ≠ 1 / 2) :
    4 / (1 + ρ.im ^ 2) ≤ reciprocalConstant := by
  classical
  let a : ActualZero := ⟨ρ, hρ⟩
  let b : ActualZero := ⟨reflect ρ, zetaSeam.reflect_zero ρ hρ⟩
  let c := conjugateZero a
  let d := conjugateZero b
  have hre : ρ.re ≠ 1 - ρ.re := fun h => hoff (by linarith)
  have him : ρ.im ≠ -ρ.im := by linarith
  have hab : a ≠ b := fun h => hre (by
    simpa only [a, b, reflect_re] using congrArg (fun z : ActualZero => (z : ℂ).re) h)
  have hcd : c ≠ d := fun h => hre (by
    simpa only [c, d, a, b, conjugateZero, Complex.conj_re, reflect_re]
      using congrArg (fun z : ActualZero => (z : ℂ).re) h)
  have hac : a ≠ c := fun h => him (by
    simpa only [a, c, conjugateZero, Complex.conj_im] using
      congrArg (fun z : ActualZero => (z : ℂ).im) h)
  have had : a ≠ d := fun h => him (by
    simpa only [a, b, d, conjugateZero, Complex.conj_im, reflect_im] using
      congrArg (fun z : ActualZero => (z : ℂ).im) h)
  have hbc : b ≠ c := fun h => him (by
    simpa only [a, b, c, conjugateZero, Complex.conj_im, reflect_im] using
      congrArg (fun z : ActualZero => (z : ℂ).im) h)
  have hbd : b ≠ d := fun h => him (by
    simpa only [b, d, conjugateZero, Complex.conj_im, reflect_im] using
      congrArg (fun z : ActualZero => (z : ℂ).im) h)
  have hsum := (ordinateInverseSquareTerm_summable.sum_le_tsum
    ({a, b, c, d} : Finset ActualZero) (fun z _ => ordinateInverseSquareTerm_nonneg z)).trans
    ordinateInverseSquareSum_le_constant
  have ha_not : a ∉ ({b, c, d} : Finset ActualZero) := by
    intro h
    rcases Finset.mem_insert.mp h with e | h'
    · exact hab e
    rcases Finset.mem_insert.mp h' with e | h''
    · exact hac e
    exact had (Finset.mem_singleton.mp h'')
  have hb_not : b ∉ ({c, d} : Finset ActualZero) := by
    intro h
    rcases Finset.mem_insert.mp h with e | h'
    · exact hbc e
    exact hbd (Finset.mem_singleton.mp h')
  have hc_not : c ∉ ({d} : Finset ActualZero) :=
    fun h => hcd (Finset.mem_singleton.mp h)
  rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not,
    Finset.sum_insert hc_not, Finset.sum_singleton] at hsum
  have ha := reciprocal_term_lower a
  have hb := reciprocal_term_lower b
  have hc := reciprocal_term_lower c
  have hd := reciprocal_term_lower d
  change 1 / (1 + ρ.im ^ 2) ≤ _ at ha
  change 1 / (1 + (reflect ρ).im ^ 2) ≤ _ at hb
  change 1 / (1 + (starRingEnd ℂ ρ).im ^ 2) ≤ _ at hc
  change 1 / (1 + (starRingEnd ℂ (reflect ρ)).im ^ 2) ≤ _ at hd
  simp only [Complex.conj_im, reflect_im, neg_sq] at hb hc hd
  rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_div, add_div, add_div]
  linarith only [ha, hb, hc, hd, hsum]

/--
info: 'RiemannResearch.Analysis.ActualZeroReciprocalConstant.four_div_one_add_im_sq_le_of_off_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms four_div_one_add_im_sq_le_of_off_line

end RiemannResearch.Analysis.ActualZeroReciprocalConstant
