/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.Analysis.ParetoMultiplicityPath
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Continuous Pareto operators recording the multiplicities

The first Pareto direction is fixed. At a zero of order m, the next
m - 1 directions enter the first corner with full weight. Between zeros
a continuous transition governs those directions. The companion operator
supplies the off-diagonal blocks of a projection on two copies.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 RiemannResearch.RH.Pareto ParetoFlag

local notation "H" => ThresholdHilbert

/-- The additional coordinate directions above the reference line. -/
def band (n : ℕ) : H →L[ℝ] H := flag n - flag 1

theorem band_laws {n : ℕ} (hn : 1 ≤ n) :
    (∀ x, band n (band n x) = band n x) ∧
    (∀ x, flag 1 (band n x) = 0) ∧ (∀ x, band n (flag 1 x) = 0) := by
  have h₁ (x : H) : flag 1 (band n x) = 0 := by
    simp only [band, sub_apply, map_sub, flag_min_left hn, flag_apply, sub_self]
  have h₂ (x : H) : band n (flag 1 x) = 0 := by
    simp only [band, sub_apply, flag_min_right hn, flag_apply, sub_self]
  refine ⟨fun x => ?_,h₁,h₂⟩
  change flag n (band n x) - flag 1 (band n x) = _
  rw [h₁, sub_zero]
  simp only [band, sub_apply, map_sub, flag_apply, flag_min_right hn]

theorem band_symmetric (n : ℕ) (x y : H) :
    inner ℝ (band n x) y = inner ℝ x (band n y) := by
  simp only [band, sub_apply, inner_sub_left, inner_sub_right, flag_symmetric]

def crossWeight (u : ℝ) : ℝ := Real.sqrt (u - u^2)

/-- The first corner, a continuous operator field on the whole plane. -/
def corner (z : ℂ) : H →L[ℝ] H :=
  flag 1 + pulse (fun ρ u => u • band (zeroMult ρ)) z

def crossBlock (z : ℂ) : H →L[ℝ] H :=
  pulse (fun ρ u => crossWeight u • band (zeroMult ρ)) z

theorem continuous_corner : Continuous corner :=
  continuous_const.add (continuous_pulse (f := fun ρ u => u • band (zeroMult ρ))
    (fun _ => zero_smul _ _) (fun _ => continuous_id.smul continuous_const))

theorem continuous_crossBlock : Continuous crossBlock := by
  apply continuous_pulse (f := fun ρ u => crossWeight u • band (zeroMult ρ))
  · intro ρ
    simp [crossWeight]
  · intro ρ
    unfold crossWeight
    fun_prop

theorem in_tent {ρ z : ℂ} (hρ : IsNontrivialZero ρ) (ht : 0 < tent ρ z) :
    corner z = flag 1 + tent ρ z • band (zeroMult ρ) ∧
    crossBlock z = crossWeight (tent ρ z) • band (zeroMult ρ) := by
  unfold corner crossBlock
  rw [pulse_at (f := fun ρ u => u • band (zeroMult ρ)) (by simp) hρ ht,
    pulse_at (f := fun ρ u => crossWeight u • band (zeroMult ρ))
      (by simp [crossWeight]) hρ ht]
  exact ⟨rfl,rfl⟩

theorem at_zero {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    corner ρ = flag (zeroMult ρ) ∧ crossBlock ρ = 0 := by
  have h := in_tent hρ (show 0 < tent ρ ρ by rw [tent_self]; norm_num)
  simpa [tent_self, crossWeight, band, add_sub_cancel] using h

theorem corner_rank {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    Module.finrank ℝ (corner ρ).range = zeroMult ρ := by
  rw [(at_zero hρ).1]
  exact flag_rank _

theorem transition (z : ℂ) :
    ∃ n : ℕ, ∃ u : ℝ, 1 ≤ n ∧ 0 ≤ u ∧ u ≤ 1 ∧
      corner z = flag 1 + u • band n ∧ crossBlock z = crossWeight u • band n := by
  by_cases h : ∃ ρ, IsNontrivialZero ρ ∧ 0 < tent ρ z
  · obtain ⟨ρ,hρ,ht⟩ := h
    exact ⟨zeroMult ρ, tent ρ z, zetaSeam.one_le_mult ρ hρ,
      (tent_bounds ρ z).1, (tent_bounds ρ z).2, in_tent hρ ht⟩
  · refine ⟨1,0,le_rfl,le_rfl,zero_le_one,?_⟩
    unfold corner crossBlock
    rw [pulse_outside (f := fun ρ u => u • band (zeroMult ρ)) (by simp) h,
      pulse_outside (f := fun ρ u => crossWeight u • band (zeroMult ρ))
        (by simp [crossWeight]) h]
    simp [band]

theorem corner_of_orders_one (hs : ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1) (z : ℂ) :
    corner z = flag 1 := by
  by_cases h : ∃ ρ, IsNontrivialZero ρ ∧ 0 < tent ρ z
  · obtain ⟨ρ,hρ,ht⟩ := h
    rw [(in_tent hρ ht).1, hs ρ hρ]
    simp [band]
  · unfold corner
    rw [pulse_outside (f := fun ρ u => u • band (zeroMult ρ)) (by simp) h, add_zero]

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.band'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.band_laws'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_laws

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.band_symmetric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_symmetric

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.crossWeight'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossWeight

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.corner'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corner

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.crossBlock'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossBlock

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.continuous_corner'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_corner

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.continuous_crossBlock'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_crossBlock

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.in_tent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms in_tent

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.at_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms at_zero

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.corner_rank'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corner_rank

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.transition'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transition

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.corner_of_orders_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corner_of_orders_one

end RiemannResearch.Analysis.ParetoMultiplicity
