/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPoles
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# Radial recovery of the quadratic Selberg charge

The local Laurent expansion in QuadraticSelbergPoles determines the
boundary value of the second zeta quotient at a single zero. Multiplying
by the dyadic Fourier multiplier gives the exact charge entering the
localized expansion. These local statements require no zero-location
hypothesis.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- Normalize the second quotient by the square of a horizontal displacement. -/
def radial (ρ : ℂ) (a : ℝ) : ℂ :=
  (a : ℂ) ^ 2 * (deriv (deriv riemannZeta) (ρ + a) / riemannZeta (ρ + a))

/-- Exact recovery of the excess of a single nontrivial zero. -/
theorem radial_limit {ρ : ℂ} (h : IsNontrivialZero ρ) :
    Tendsto (radial ρ) (𝓝[>] (0 : ℝ))
      (𝓝 ((zeroMult ρ : ℂ) * ((zeroMult ρ : ℂ) - 1))) := by
  obtain ⟨g, hg, he⟩ := second_at_zero h
  let c := (zeroMult ρ : ℂ) * ((zeroMult ρ : ℂ) - 1)
  have hc : ContinuousAt (fun z : ℂ => c + (z - ρ) * g z) ρ :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hg.continuousAt)
  have hs : Tendsto (fun a : ℝ => ρ + (a : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] ρ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : ContinuousAt (fun a : ℝ => ρ + (a : ℂ)) 0 := by fun_prop
      simpa using ht.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact add_ne_left.mpr (Complex.ofReal_ne_zero.mpr (show 0 < a from ha).ne')
  have ht : Tendsto (fun z : ℂ => c + (z - ρ) * g z) (𝓝[≠] ρ) (𝓝 c) := by
    simpa using hc.continuousWithinAt (s := ({ρ} : Set ℂ)ᶜ) |>.tendsto
  apply (ht.comp hs).congr'
  filter_upwards [self_mem_nhdsWithin, hs.eventually he] with a ha hlocal
  have hn := Complex.ofReal_ne_zero.mpr (show 0 < a from ha).ne'
  dsimp only [Function.comp_def, radial, c]
  rw [hlocal, add_sub_cancel_left]
  field_simp

/-- A zero radial limit is equivalent to simplicity at the chosen zero. -/
theorem radial_zero_iff {ρ : ℂ} (h : IsNontrivialZero ρ) :
    Tendsto (radial ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔ zeroMult ρ = 1 := by
  constructor
  · intro hzero
    have he := tendsto_nhds_unique (radial_limit h) hzero
    have hm : (zeroMult ρ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (zetaSeam.one_le_mult ρ h))
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm)
  · intro hm
    simpa only [hm, Nat.cast_one, sub_self, mul_zero] using radial_limit h

/-- Multiplying the recovered excess by the strictly positive dyadic
weight gives the arithmetic expansion's real charge, viewed in ℂ. -/
theorem weighted_radial_limit (ρ : NontrivialZero) :
    Tendsto (fun a : ℝ => (multiplier ρ.val.im : ℂ) * radial ρ.val a)
      (𝓝[>] (0 : ℝ)) (𝓝 (charge ρ : ℂ)) := by
  have ht := (radial_limit ρ.property).const_mul (multiplier ρ.val.im : ℂ)
  rw [charge, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast, mul_comm]
  exact ht

/-- It is enough to bound the real part by one along arbitrarily small
positive displacements. A multiple zero has radial limit at least two. -/
theorem radial_small_iff {ρ : ℂ} (h : IsNontrivialZero ρ) :
    (∃ᶠ a in 𝓝[>] (0 : ℝ), (radial ρ a).re ≤ 1) ↔ zeroMult ρ = 1 := by
  constructor
  · intro hf
    by_contra hne
    have hm := zetaSeam.one_le_mult ρ h
    have hh : (2 : ℝ) ≤ zeroMult ρ := by exact_mod_cast (show 2 ≤ zeroMult ρ by omega)
    have hp : 1 < ((zeroMult ρ : ℂ) * ((zeroMult ρ : ℂ) - 1)).re := by
      simp only [Complex.mul_re, Complex.natCast_re, Complex.sub_re, Complex.one_re,
        Complex.natCast_im, zero_mul, sub_zero]
      nlinarith
    have ht := (Complex.continuous_re.continuousAt.tendsto.comp
      (radial_limit h)).eventually (lt_mem_nhds hp)
    obtain ⟨a, hle, hlt⟩ := (hf.and_eventually ht).exists
    exact (not_lt_of_ge hle) hlt
  · intro hm
    have ht := Complex.continuous_re.continuousAt.tendsto.comp ((radial_zero_iff h).mpr hm)
    exact ((ht.eventually (gt_mem_nhds (by simp : (0 : ℂ).re < 1))).mono
      fun _ ha => ha.le).frequently

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.radial_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radial_limit

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.radial_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radial_zero_iff

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.weighted_radial_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_radial_limit

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.radial_small_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radial_small_iff

end RiemannResearch.Analysis.QuadraticSelbergWindow
