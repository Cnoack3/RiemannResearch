/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.Basic
import Lean.Util.CollectAxioms

/-!
# Operator-norm rigidity for idempotents

Source: user-provided constant-rank argument for zeta multiplicities.
Proximity gives injectivity of either map on the other's range. This
preserves the full algebraic dimension of the range, even on an
infinite-dimensional ambient space. Neither completeness nor symmetry
of the idempotents is required.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.ProjectionRank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem rank_le (P Q : E →L[ℝ] E) (hP : ∀ v, P (P v) = P v)
    (h : ‖P - Q‖ < 1) : Module.rank ℝ P.range ≤ Module.rank ℝ Q.range := by
  let F : P.range →ₗ[ℝ] Q.range := Q.toLinearMap.rangeRestrict.comp P.range.subtype
  have hfix (u : E) (hu : u ∈ P.range) : P u = u := by
    obtain ⟨v, rfl⟩ := hu
    exact hP v
  have hi : Function.Injective F := by
    intro x y hxy
    have he : Q x = Q y := congrArg Subtype.val hxy
    have h₁ : (P - Q) ((x : E) - (y : E)) = (x : E) - y := by
      rw [sub_apply, map_sub, map_sub, he, sub_self, sub_zero,
        hfix _ x.property, hfix _ y.property]
    apply Subtype.ext
    by_contra hne
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h₂ := (P - Q).le_opNorm ((x : E) - y)
    rw [h₁] at h₂
    exact h₂.not_gt (mul_lt_of_lt_one_left hp h)
  exact LinearMap.rank_le_of_injective F hi

/-- Two idempotents at distance less than one have equal cardinal ranks. -/
theorem rank_eq_of_norm_sub_lt_one (P Q : E →L[ℝ] E) (hP : ∀ v, P (P v) = P v)
    (hQ : ∀ v, Q (Q v) = Q v) (h : ‖P - Q‖ < 1) :
    Module.rank ℝ P.range = Module.rank ℝ Q.range :=
  le_antisymm (rank_le P Q hP h) (rank_le Q P hQ ((norm_sub_rev _ _).trans_lt h))

theorem finrank_eq_of_norm_sub_lt_one (P Q : E →L[ℝ] E) (hP : ∀ v, P (P v) = P v)
    (hQ : ∀ v, Q (Q v) = Q v) (h : ‖P - Q‖ < 1) :
    Module.finrank ℝ P.range = Module.finrank ℝ Q.range :=
  congrArg Cardinal.toNat (rank_eq_of_norm_sub_lt_one P Q hP hQ h)

/-- A finite-dimensional range propagates to every idempotent at
distance strictly below one. -/
theorem finite_of_norm_sub_lt_one (P Q : E →L[ℝ] E) (hP : ∀ v, P (P v) = P v)
    (hQ : ∀ v, Q (Q v) = Q v) (h : ‖P - Q‖ < 1) [Module.Finite ℝ P.range] :
    Module.Finite ℝ Q.range := by
  apply Module.rank_lt_aleph0_iff.mp
  rw [← rank_eq_of_norm_sub_lt_one P Q hP hQ h]
  exact Module.rank_lt_aleph0_iff.mpr inferInstance

variable {X : Type*} [TopologicalSpace X]

/-- Ranks of idempotents are locally constant in the operator norm. -/
theorem locally_constant_rank (P : X → E →L[ℝ] E) (hc : Continuous P)
    (hp : ∀ x v, P x (P x v) = P x v) :
    IsLocallyConstant (fun x => Module.rank ℝ (P x).range) := by
  intro s
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [hc.continuousAt (Metric.ball_mem_nhds (P x) zero_lt_one)] with y hy
  change Module.rank ℝ (P y).range ∈ s
  have h : ‖P y - P x‖ < 1 := by
    rw [← dist_eq_norm]
    exact hy
  rw [rank_eq_of_norm_sub_lt_one (P y) (P x) (hp y) (hp x) h]
  exact hx

variable [PreconnectedSpace X]

/-- A single finite-rank fiber forces the same dimension everywhere. -/
theorem constant_rank (P : X → E →L[ℝ] E) (hc : Continuous P)
    (hp : ∀ x v, P x (P x v) = P x v) (x y : X) :
    Module.rank ℝ (P x).range = Module.rank ℝ (P y).range :=
  (locally_constant_rank P hc hp).apply_eq_of_preconnectedSpace x y

theorem constant_finrank (P : X → E →L[ℝ] E) (hc : Continuous P)
    (hp : ∀ x v, P x (P x v) = P x v) (x y : X) :
    Module.finrank ℝ (P x).range = Module.finrank ℝ (P y).range :=
  congrArg Cardinal.toNat (constant_rank P hc hp x y)

/-- info: 'RiemannResearch.Analysis.ProjectionRank.rank_eq_of_norm_sub_lt_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_eq_of_norm_sub_lt_one

/-- info: 'RiemannResearch.Analysis.ProjectionRank.finrank_eq_of_norm_sub_lt_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finrank_eq_of_norm_sub_lt_one

/-- info: 'RiemannResearch.Analysis.ProjectionRank.finite_of_norm_sub_lt_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_of_norm_sub_lt_one

/-- info: 'RiemannResearch.Analysis.ProjectionRank.locally_constant_rank'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms locally_constant_rank

/-- info: 'RiemannResearch.Analysis.ProjectionRank.constant_rank'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_rank

/-- info: 'RiemannResearch.Analysis.ProjectionRank.constant_finrank'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_finrank

end RiemannResearch.Analysis.ProjectionRank
