/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityCorner
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.Analysis.ProjectionDilation
import RiemannResearch.Analysis.ProjectionRank
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# An operator-norm continuous projection on two Pareto spaces

Compression to the first summand records each order exactly at its
zero. The full projection always has infinite-dimensional range.
The product uses the maximum norm, equivalent to the Hilbert sum
norm. Symmetry is with respect to the sum of the inner products.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 RiemannResearch.RH.Pareto ParetoFlag ProjectionDilation

local notation "H" => ThresholdHilbert

def lift (z : ℂ) : H × H →L[ℝ] H × H := block (corner z) (crossBlock z)

theorem continuous_lift : Continuous lift :=
  continuous_block continuous_corner continuous_crossBlock

theorem lift_idempotent (z : ℂ) (x : H × H) : lift z (lift z x) = lift z x := by
  obtain ⟨n, u, hn, hu, hv, h₁, h₂⟩ := transition z
  have he : u^2 + crossWeight u ^ 2 = u := by
    rw [crossWeight, Real.sq_sqrt (by nlinarith : 0 ≤ u - u^2)]
    ring
  obtain ⟨hb, hl, hr⟩ := band_laws hn
  unfold lift
  rw [h₁, h₂]
  exact block_base_idempotent (flag_apply 1) hb hl hr he x

theorem lift_symmetric (z : ℂ) (x y : H × H) :
    pairing (lift z x) y = pairing x (lift z y) := by
  obtain ⟨n, u, _, _, _, h₁, h₂⟩ := transition z
  apply block_symmetric
  · intro v w
    rw [h₁]
    simp only [add_apply, smul_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      flag_symmetric, band_symmetric]
  · intro v w
    rw [h₂]
    simp only [smul_apply, real_inner_smul_left, real_inner_smul_right,
      band_symmetric]

theorem lift_at_zero {ρ : ℂ} (hρ : IsNontrivialZero ρ) (x y : H) :
    lift ρ (x,y) = (flag (zeroMult ρ) x, y - flag (zeroMult ρ) y) := by
  simp [lift, block_apply, (at_zero hρ).1, (at_zero hρ).2]

theorem lift_constant_rank (z w : ℂ) :
    Module.rank ℝ (lift z).range = Module.rank ℝ (lift w).range :=
  ProjectionRank.constant_rank lift continuous_lift lift_idempotent z w

theorem lift_infinite (z : ℂ) : ¬ FiniteDimensional ℝ (lift z).range := by
  apply block_infinite
  intro h
  let _ : FiniteDimensional ℝ H := h
  let n := Module.finrank ℝ H
  have hl := Submodule.finrank_le (LinearMap.range (flag (n+1)).toLinearMap)
  rw [flag_rank] at hl
  exact (Nat.not_succ_le_self n) hl

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lift'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lift

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.continuous_lift'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_lift

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lift_idempotent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lift_idempotent

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lift_symmetric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lift_symmetric

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lift_at_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lift_at_zero

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lift_constant_rank'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lift_constant_rank

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lift_infinite'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lift_infinite

end RiemannResearch.Analysis.ParetoMultiplicity
