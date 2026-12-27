/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PhysicalHeadResidualLift
import RiemannResearch.RH.ThresholdHilbertAdjoint
import RiemannResearch.RH.ThresholdHilbertSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Lean.Util.CollectAxioms

/-!
# Finite-rank flags in the Pareto Hilbert space

The range at index n is the span of the physical point masses at
sites one through n. The zero anchor contributes no dimension.
Distinct ranks are separated in operator norm. Thus assigning this
flag to a zeta zero according to its multiplicity gives an exact
pointwise realization. Continuity on a connected space extending
those assignments is a separate question.
-/

noncomputable section
namespace RiemannResearch.Analysis.ParetoFlag
open RiemannResearch.RH.Pareto
open RiemannResearch.RH.Pareto.CoupledResidual

/-- Orthogonal projection onto the first n physical Pareto sites. -/
def flag (n : ℕ) : ThresholdHilbert →L[ℝ] ThresholdHilbert := (physicalHead n).starProjection

theorem flag_coordinate (n : ℕ) (x : ThresholdHilbert) (k : ℕ) :
    hilbertSequence (flag n x) (k + 1) =
      if k < n then hilbertSequence x (k + 1) else 0 :=
  physicalHead_projection_apply n x k

private theorem atom_independent (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin n => hilbertAtom (i.val + 1) (Nat.succ_pos _)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg hilbertSequenceLinear hc
  rw [map_sum, map_zero] at h
  have h' := congrFun h (i.val + 1)
  have he (j : Fin n) :
      hilbertSequenceLinear (hilbertAtom (j.val + 1) (Nat.succ_pos _)) (i.val + 1) =
        if i = j then 1 else 0 := by
    change hilbertSequence (hilbertAtom (j.val + 1) (Nat.succ_pos _)) (i.val + 1) = _
    rw [hilbertAtom_sequence]
    simp [Fin.val_inj]
  simpa only [map_smul, Finset.sum_apply, Pi.smul_apply, he, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply] using h'

theorem flag_range (n : ℕ) : LinearMap.range (flag n).toLinearMap = physicalHead n :=
  Submodule.range_starProjection _

theorem flag_finite (n : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (flag n).toLinearMap) := by
  rw [flag_range]
  infer_instance

theorem flag_rank (n : ℕ) :
    Module.finrank ℝ (LinearMap.range (flag n).toLinearMap) = n := by
  rw [flag_range, physicalHead, finrank_span_eq_card (atom_independent n), Fintype.card_fin]

theorem flag_min_left {m n : ℕ} (h : m ≤ n) (x : ThresholdHilbert) :
    flag m (flag n x) = flag m x := by
  apply physicalHead_projection_eq_of_coordinates
  intro i
  rw [flag_coordinate, if_pos (lt_of_lt_of_le i.isLt h)]

theorem flag_min_right {m n : ℕ} (h : m ≤ n) (x : ThresholdHilbert) :
    flag n (flag m x) = flag m x := by
  apply hilbertSequence_injective
  funext k
  cases k with
  | zero => simp
  | succ j =>
    rw [flag_coordinate n, flag_coordinate m]
    by_cases hj : j < n
    · rw [if_pos hj]
    · rw [if_neg hj, if_neg (mt (fun hjm => lt_of_lt_of_le hjm h) hj)]

theorem flag_apply (n : ℕ) (x : ThresholdHilbert) : flag n (flag n x) = flag n x :=
  flag_min_left le_rfl x

theorem flag_symmetric (n : ℕ) (x y : ThresholdHilbert) :
    inner ℝ (flag n x) y = inner ℝ x (flag n y) := by
  have hx := Submodule.starProjection_inner_eq_zero x _
    ((physicalHead n).starProjection_apply_mem y)
  have hy := Submodule.starProjection_inner_eq_zero y _
    ((physicalHead n).starProjection_apply_mem x)
  rw [inner_sub_left, sub_eq_zero] at hx hy
  simp only [flag]
  rw [real_inner_comm y _, hy, real_inner_comm, ← hx]

private theorem separated_of_lt {m n : ℕ} (h : m < n) : 1 ≤ ‖flag m - flag n‖ := by
  let x := hilbertAtom (m + 1) (Nat.succ_pos m)
  have hx : x ≠ 0 := by
    intro he
    have hz : hilbertSequence (0 : ThresholdHilbert) = 0 := hilbertSequenceLinear.map_zero
    have hc : hilbertSequence x (m + 1) = 1 := by
      unfold x
      rw [hilbertAtom_sequence]
      simp
    rw [he, hz, Pi.zero_apply] at hc
    exact zero_ne_one hc
  have hxm : flag m x = 0 := by
    refine (physicalHead_projection_zero_iff m x).mpr ?_
    intro i
    have hi := i.isLt.ne
    unfold x
    rw [hilbertAtom_sequence]
    simp [hi]
  have hxn : flag n x = x := by
    have hmem : x ∈ LinearMap.range (flag n).toLinearMap := by
      rw [flag_range]
      exact physicalHead_atom_mem n ⟨m,h⟩
    obtain ⟨y, hy⟩ := hmem
    change flag n y = x at hy
    rw [← hy, flag_apply]
  have hle := (flag m - flag n).le_opNorm x
  rw [sub_apply, hxm, hxn, zero_sub, norm_neg] at hle
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) (norm_pos_iff.mpr hx)

/-- A single additional coordinate costs at least one in operator norm. -/
theorem flag_separated {m n : ℕ} (h : m ≠ n) : 1 ≤ ‖flag m - flag n‖ := by
  rcases lt_or_gt_of_ne h with hmn | hnm
  · exact separated_of_lt hmn
  · rw [norm_sub_rev]
    exact separated_of_lt hnm

private theorem norm_sub_le_of_le {m n : ℕ} (h : m ≤ n) : ‖flag m - flag n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [sub_apply, one_mul, norm_sub_rev, ← flag_min_left h x]
  refine le_trans ?_ ((physicalHead n).norm_starProjection_apply_le x)
  change ‖flag n x - (physicalHead m).starProjection (flag n x)‖ ≤ ‖flag n x‖
  rw [Submodule.starProjection_minimal]
  have hb : BddBelow (Set.range (fun y : physicalHead m => ‖flag n x - (y : ThresholdHilbert)‖)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
  exact (ciInf_le hb 0).trans (by simp)

/-- The cost of changing the number of retained sites is exactly one. -/
theorem flag_norm_sub {m n : ℕ} (h : m ≠ n) : ‖flag m - flag n‖ = 1 := by
  refine le_antisymm ?_ (flag_separated h)
  rcases le_total m n with hmn | hnm
  · exact norm_sub_le_of_le hmn
  · rw [norm_sub_rev]
    exact norm_sub_le_of_le hnm

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_coordinate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_coordinate

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_range

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_finite

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_rank

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_min_left' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_min_left

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_min_right' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_min_right

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_apply

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_symmetric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_symmetric

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_separated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_separated

/-- info: 'RiemannResearch.Analysis.ParetoFlag.flag_norm_sub' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flag_norm_sub

end RiemannResearch.Analysis.ParetoFlag
