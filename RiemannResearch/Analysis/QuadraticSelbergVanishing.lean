/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergTwo
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.QuadraticSelbergFixedPrime
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergSampling
import RiemannResearch.Analysis.QuadraticSelbergPairSeries
import RiemannResearch.Analysis.QuadraticSelbergAbel
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# The unscaled prime two and the exact remaining estimate

All limits in this module refer to the localized second von Mangoldt
residual. Under RH, the fixed-prime question is equivalent to a single
nonpositive limit at two. The sign required for simplicity is open.
The Abel cancellation identity averages over a different variable.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

open Zeta23 SelbergSharp
open LiCriterion (NontrivialZero)

theorem simple_iff_localized (rh : RiemannHypothesis) :
    Simple ↔ DilationCap residual 0 := by
  refine ⟨?_, simple_of_localized rh⟩
  intro hs
  apply (localized_iff_simple rh).mpr
  intro ρ hz
  have h : IsZero ρ := by
    refine ⟨hz.1, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have hp := hz.2.1
      rw [hn] at hp
      simp at hp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro h
      have hlt := hz.2.2
      rw [h, Complex.one_re] at hlt
      exact lt_irrefl _ hlt
  exact (mult_one_iff rh ⟨ρ,h⟩).mpr (hs ρ h)

theorem simple_iff_two_nonpositive (rh : RiemannHypothesis) :
    Simple ↔ sineLimit 2 ≤ 0 := by
  constructor
  · intro hs
    have hp := (prime_decay_iff_localized rh).mpr ((simple_iff_localized rh).mp hs)
    exact (tendsto_nhds_unique (tendsto_sineLimit rh 2) (all_sine_zero_of_prime_decay rh hp 2)).le
  · intro h
    apply simple_of_two rh
    intro ε hε
    exact ((tendsto_sineLimit rh 2).eventually (ge_mem_nhds (h.trans_lt hε))).frequently

/-- The one-prime target, with simplicity expressed directly by the
nonvanishing of the derivative of the Riemann zeta function. -/
theorem fixed_prime_vanishing_iff (rh : RiemannHypothesis) :
    (∀ p : ℕ, p.Prime → Tendsto (sineResponse residual p) atTop (𝓝 0)) ↔ Simple := by
  constructor
  · intro h
    apply (simple_iff_two_nonpositive rh).mpr
    exact (tendsto_nhds_unique (tendsto_sineLimit rh 2) (h 2 Nat.prime_two)).le
  · intro h p _
    exact all_sine_zero_of_prime_decay rh
      ((prime_decay_iff_localized rh).mpr ((simple_iff_localized rh).mp h)) p

/-- One repeated zero would give an explicit lower bound at the prime two. -/
theorem two_lower_at_zero (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    Real.log 2 / Real.pi * charge ρ ^ 2 ≤ sineLimit 2 := by
  have ht := (two_response_bounds rh (tendsto_sineLimit rh 2)).1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ = 2 * Real.log 2 / Real.pi * (charge ρ ^ 2 / 2) := by ring
    _ ≤ 2 * Real.log 2 / Real.pi * energy :=
      mul_le_mul_of_nonneg_left (energy_lower ρ) (by positivity)
    _ ≤ _ := ht

theorem two_positive_of_multiple (rh : RiemannHypothesis)
    (ρ : NontrivialZero) (hm : zeroMult ρ.val ≠ 1) :
    0 < sineLimit 2 := by
  have hq := (show 0 < 2 * multiplier ρ.val.im from
    mul_pos (by norm_num) (multiplier_pos _)).trans_le (repeated_charge ρ hm)
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact lt_of_lt_of_le (by positivity) (two_lower_at_zero rh ρ)

/-- A constant unit signal has Abel cancellation and a positive response
at two. Hence the aggregate cancellation theorem alone cannot be applied
as a pointwise uniqueness statement. This comparison concerns a model
signal and makes no assertion about the arithmetic residual. -/
theorem unit_signal_abel (rh : RiemannHypothesis) :
    Tendsto (fun u : ℝ => (u : ℂ) * sampleDirichlet Real.sin u)
      (𝓝[>] 0) (𝓝 0) ∧ 0 < Real.sin (Real.log 2) := by
  let x : Set.Icc (-(1:ℝ)) 1 := ⟨1, by norm_num, le_rfl⟩
  have hx : sineSignal (Measure.dirac x) = Real.sin := by
    funext t
    unfold sineSignal
    rw [integral_dirac]
    simp [x, Complex.exp_im]
  constructor
  · rw [← hx]
    exact abel_cancellation rh (Measure.dirac x)
  · exact Real.sin_pos_of_pos_of_lt_pi (Real.log_pos (by norm_num))
      (by linarith only [Real.log_two_lt_d9, Real.pi_gt_three])

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_iff_two_nonpositive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_two_nonpositive

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.fixed_prime_vanishing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_prime_vanishing_iff

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_lower_at_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_lower_at_zero

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_positive_of_multiple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_positive_of_multiple

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.unit_signal_abel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_signal_abel

end RiemannResearch.Analysis.QuadraticSelbergWindow
