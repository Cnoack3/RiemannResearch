/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityCorner
import RiemannResearch.Analysis.ParetoMultiplicityPath
import RiemannResearch.Analysis.ParetoMultiplicityRank
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergVanishing
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Exact obstruction in the compressed Pareto projection

The defect of idempotence is at most 1/4. At a repeated zero it
attains 1/4 on the same vertical line within half the local radius.
The strict bound is therefore a criterion, not a consequence of the
existence of the continuous projection on the doubled space.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 RiemannResearch.RH.Pareto ParetoFlag SelbergSharp QuadraticSelbergWindow

/-- Norm of the error made by applying the first corner twice. -/
def defect (z : ℂ) : ℝ := ‖corner z - (corner z).comp (corner z)‖

theorem error_identity {z : ℂ} {n : ℕ} {u : ℝ} (hn : 1 ≤ n)
    (he : corner z = flag 1 + u • band n) :
    corner z - (corner z).comp (corner z) = (u - u^2) • band n := by
  obtain ⟨hb,hl,hr⟩ := band_laws hn
  rw [he]
  ext x : 1
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, map_add, map_smul,
    flag_apply, hl, hr, hb, smul_zero, add_zero, zero_add, smul_smul, sq, sub_smul]
  module

theorem defect_le (z : ℂ) : defect z ≤ 1/4 := by
  obtain ⟨n,u,hn,hu,hv,hc,_⟩ := transition z
  rw [defect, error_identity hn hc, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith : 0 ≤ u - u^2), band]
  by_cases he : n = 1
  · rw [he, sub_self, norm_zero, mul_zero]
    norm_num
  · rw [flag_norm_sub he, mul_one]
    nlinarith [sq_nonneg (u - 1/2)]

/-- A specified point on the same vertical line as the selected zero. -/
def halfway (ρ : ℂ) : ℂ := ρ + (radius ρ / 2 : ℝ) * Complex.I

theorem halfway_re (ρ : ℂ) : (halfway ρ).re = ρ.re := by simp [halfway]

theorem tent_halfway (ρ : ℂ) : tent ρ (halfway ρ) = 1/2 := by
  have hp := (radius_bounds ρ).1
  rw [tent, dist_eq_norm, halfway, add_sub_cancel_left, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < radius ρ / 2)]
  rw [show 1 - radius ρ / 2 / radius ρ = 1/2 by field_simp; ring]
  exact max_eq_right (by norm_num)

theorem defect_halfway {ρ : ℂ} (hρ : IsNontrivialZero ρ) (hm : zeroMult ρ ≠ 1) :
    defect (halfway ρ) = 1/4 := by
  have hc := (in_tent hρ (show 0 < tent ρ (halfway ρ) by rw [tent_halfway]; norm_num)).1
  rw [defect, error_identity (zetaSeam.one_le_mult ρ hρ) hc,
    norm_smul, band, flag_norm_sub hm, tent_halfway, Real.norm_eq_abs]
  norm_num

theorem simple_iff_vertical_defect (rh : RiemannHypothesis) :
    Simple ↔ ∀ z : ℂ, z.re = 1/2 → defect z < 1/4 := by
  rw [simple_iff_localized rh, localized_iff_simple rh]
  constructor
  · intro hs z _
    have he : (flag 1).comp (flag 1) = flag 1 := by
      ext x : 1
      exact flag_apply 1 x
    rw [defect, corner_of_orders_one hs, he, sub_self, norm_zero]
    norm_num
  · intro h ρ hρ
    by_contra hm
    have ht := h (halfway ρ) ((halfway_re ρ).trans (RH_implies_on_line rh hρ))
    exact ht.ne (defect_halfway hρ hm)

theorem response_iff_vertical_defect (rh : RiemannHypothesis) :
    sineLimit 2 ≤ 0 ↔ ∀ z : ℂ, z.re = 1/2 → defect z < 1/4 :=
  (simple_iff_two_nonpositive rh).symm.trans (simple_iff_vertical_defect rh)

/-- One and the same positive zero witnesses the quarter defect and a
permanent unit displacement of the cutoff flag. The response at two
is then positive. -/
theorem failure_witness (rh : RiemannHypothesis) (hs : ¬ Simple) :
    ∃ ρ : ℂ, IsNontrivialZero ρ ∧ 0 < ρ.im ∧ zeroMult ρ ≠ 1 ∧
      defect (halfway ρ) = 1/4 ∧ 0 < sineLimit 2 ∧
      ∀ T : ℝ, ρ.im ≤ T → ‖gramFlag T - gramFlag 0‖ = 1 := by
  obtain ⟨U, hU⟩ := not_forall.mp (mt (simple_iff_lost rh).mpr hs)
  obtain ⟨ρ, hρ⟩ := not_forall.mp (mt (lost_zero_iff rh U).mpr hU)
  obtain ⟨hz, hm⟩ := Classical.not_imp.mp hρ
  obtain ⟨hroot, hpos, _⟩ := ActualZeroOrdinate.mem_cutoff.mp hz
  refine ⟨ρ,hroot,hpos,hm,defect_halfway hroot hm,
    two_positive_of_multiple rh ⟨ρ,hroot⟩ hm, fun T ht => ?_⟩
  unfold gramFlag
  apply flag_norm_sub
  intro he
  have hzero := (Nat.add_right_cancel he).trans (lost_base rh)
  exact hm ((lost_zero_iff rh T).mp hzero ρ
    (ActualZeroOrdinate.mem_cutoff.mpr ⟨hroot,hpos,ht⟩))

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.defect'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.error_identity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms error_identity

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.defect_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_le

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.halfway'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfway

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.halfway_re'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfway_re

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.tent_halfway'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tent_halfway

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.defect_halfway'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_halfway

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.simple_iff_vertical_defect'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_vertical_defect

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.response_iff_vertical_defect'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_iff_vertical_defect

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.failure_witness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms failure_witness

end RiemannResearch.Analysis.ParetoMultiplicity
