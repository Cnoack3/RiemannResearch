/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroAnalyticDiagonal
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.GaussianZeroExcess
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Quadratic multiplicities at the Selberg boundary

This is the quadratic variant of the inclusive count in
`SelbergTiltRH`. The denominator still counts occurrences linearly.
Coincidences of distinct roots at the same ordinate are excluded from the
numerator by definition. The passage to ordinate collisions uses RH.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ActualZeroCollisionCertificate

/-- Each distinct root contributes the square of its analytic order. -/
def quadraticSelbergTilt (T b y : ℝ) : ℝ :=
  ((∑ ρ ∈ cutoff T, if 1 / 2 + y / Real.log T ≤ ρ.re then
    (zeroMult ρ : ℝ) ^ 2 else 0) / (Ncount 0 T : ℝ)) * Real.exp (b * y)

/-- The support is unchanged by squaring the multiplicities. -/
theorem quadraticSelbergTilt_eq_of_RH (rh : RiemannHypothesis) {T : ℝ}
    (hn : 0 < Ncount 0 T) (b : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    quadraticSelbergTilt T b y =
      if y = 0 then (analyticPairCount T : ℝ) / (Ncount 0 T : ℝ) else 0 := by
  have line : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 :=
    fun _ hm => RH_implies_on_line rh (mem_cutoff.mp hm).1
  unfold quadraticSelbergTilt
  rcases hy.eq_or_lt with h | h
  · subst y
    rw [if_pos rfl, mul_zero, Real.exp_zero, mul_one, zero_div, add_zero,
      analyticPairCount_eq_sum_sq, Nat.cast_sum]
    congr 1
    exact Finset.sum_congr rfl fun ρ hm => by rw [if_pos (line ρ hm).ge, Nat.cast_pow]
  · have hs : (1 : ℝ) / 2 < 1 / 2 + y / Real.log T :=
      lt_add_of_pos_right _ (div_pos h (Real.log_pos (one_lt_height_of_count_pos hn)))
    rw [if_neg h.ne', Finset.sum_eq_zero, zero_div, zero_mul]
    intro ρ hm
    rw [line ρ hm, if_neg (not_le.mpr hs)]

theorem quadratic_boundary (rh : RiemannHypothesis) {T : ℝ} (hn : 0 < Ncount 0 T)
    (b : ℝ) :
    quadraticSelbergTilt T b 0 = (actualCollision T : ℝ) / (Ncount 0 T : ℝ) := by
  have hc := (collision_eq_analyticPairCount_iff T).mpr
    (fun _ hm => RH_implies_on_line rh (mem_cutoff.mp hm).1)
  rw [quadraticSelbergTilt_eq_of_RH rh hn b le_rfl, if_pos rfl, hc]

/-- Exact excess in occurrence units. A double root costs two units. -/
theorem quadratic_boundary_excess (rh : RiemannHypothesis) {T : ℝ}
    (hn : 0 < Ncount 0 T) (b : ℝ) :
    (Ncount 0 T : ℝ) * (quadraticSelbergTilt T b 0 - 1) =
      ∑ ρ ∈ cutoff T, (zeroMult ρ : ℝ) * ((zeroMult ρ : ℝ) - 1) := by
  have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
  rw [quadraticSelbergTilt_eq_of_RH rh hn b le_rfl, if_pos rfl,
    mul_sub, mul_div_cancel₀ _ hp.ne', mul_one, analyticPairCount_eq_sum_sq,
    count_eq_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [Nat.cast_pow]
  ring

theorem quadratic_boundary_lt_iff (rh : RiemannHypothesis) {T : ℝ}
    (hn : 0 < Ncount 0 T) (b : ℝ) :
    quadraticSelbergTilt T b 0 < 1 + 2 / (Ncount 0 T : ℝ) ↔
      actualCollision T < Ncount 0 T + 2 := by
  have hp : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hn
  rw [quadratic_boundary rh hn, div_lt_iff₀ hp, add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  exact_mod_cast Iff.rfl

/-- The open strict estimate and simplicity are equivalent, even when the
tilt is allowed to depend on height. -/
theorem quadratic_boundary_cofinal_iff (rh : RiemannHypothesis) (b : ℝ → ℝ) :
    (∃ᶠ T : ℝ in atTop, 0 < Ncount 0 T ∧
      quadraticSelbergTilt T (b T) 0 < 1 + 2 / (Ncount 0 T : ℝ)) ↔
      ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  constructor
  · intro hf
    exact (WeightedHorizontalMultiplicity.collision_cofinal_iff.mp
      (hf.mono fun T h => (quadratic_boundary_lt_iff rh h.1 (b T)).mp h.2)).2
  · intro hs
    have hc := WeightedHorizontalMultiplicity.collision_cofinal_iff.mpr ⟨rh, hs⟩
    exact (hc.and_eventually eventually_count_pos).mono fun T h =>
      ⟨h.2, (quadratic_boundary_lt_iff rh h.2 (b T)).mpr h.1⟩

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.quadratic_boundary_excess' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_boundary_excess

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.quadratic_boundary_cofinal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_boundary_cofinal_iff

end RiemannResearch.Analysis.ActualZeroOrdinate
