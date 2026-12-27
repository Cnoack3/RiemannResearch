/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# Projection dilation over a complementary block

Continuous scalar weights can move a projection from one copy of a
space to the other. The direct-sum pairing is written explicitly on
the product, which carries the equivalent maximum norm. The two diagonal
corners add to the identity, forcing infinite rank in infinite dimension
even if the first corner always has finite rank.
-/

noncomputable section
namespace RiemannResearch.Analysis.ProjectionDilation

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A two-by-two block with complementary diagonal entries. -/
def block (A B : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.inl ℝ E E).comp
    (A.comp (ContinuousLinearMap.fst ℝ E E) + B.comp (ContinuousLinearMap.snd ℝ E E)) +
  (ContinuousLinearMap.inr ℝ E E).comp
    (B.comp (ContinuousLinearMap.fst ℝ E E) + ContinuousLinearMap.snd ℝ E E -
      A.comp (ContinuousLinearMap.snd ℝ E E))

theorem block_apply (A B : E →L[ℝ] E) (x : E × E) :
    block A B x = (A x.1 + B x.2, B x.1 + x.2 - A x.2) := by
  simp [block]

private theorem cont_right {X F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → E →L[ℝ] F} (hf : Continuous f) (g : F →L[ℝ] G) :
    Continuous fun x => g.comp (f x) :=
  ((ContinuousLinearMap.compL ℝ E F G) g).continuous.comp hf

private theorem cont_left {X F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → F →L[ℝ] G} (hf : Continuous f) (g : E →L[ℝ] F) :
    Continuous fun x => (f x).comp g :=
  ((ContinuousLinearMap.compL ℝ E F G).flip g).continuous.comp hf

theorem continuous_block {X : Type*} [TopologicalSpace X] {A B : X → E →L[ℝ] E}
    (ha : Continuous A) (hb : Continuous B) :
    Continuous (fun x => block (A x) (B x)) := by
  unfold block
  exact (cont_right ((cont_left ha _).add (cont_left hb _)) _).add
    (cont_right (((cont_left hb _).add continuous_const).sub (cont_left ha _)) _)

/-- A fixed projection can be held in the first corner while an
annihilating projection transfers between corners. -/
theorem block_base_idempotent {P Q : E →L[ℝ] E}
    (hp : ∀ x, P (P x) = P x) (hq : ∀ x, Q (Q x) = Q x)
    (hpq : ∀ x, P (Q x) = 0) (hqp : ∀ x, Q (P x) = 0)
    {a b : ℝ} (h : a ^ 2 + b ^ 2 = a) (x : E × E) :
    block (P + a • Q) (b • Q) (block (P + a • Q) (b • Q) x) =
      block (P + a • Q) (b • Q) x := by
  have h' : a * a = a - b * b := by linarith
  simp only [block_apply, Prod.mk.injEq, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, map_add, map_sub, map_smul, hp, hq, hpq, hqp,
    smul_add, smul_sub, smul_smul, h', sub_smul, smul_zero]
  constructor <;> module

/-- The diagonal corners reconstruct the input exactly. -/
theorem block_recover (A B : E →L[ℝ] E) (x : E) :
    (block A B (x, 0)).1 + (block A B (0, x)).2 = x := by
  simp [block_apply]

/-- Finite rank of the dilation would already imply finite dimension
of the underlying space. This implication does not require idempotence. -/
theorem block_infinite (A B : E →L[ℝ] E) (hE : ¬ FiniteDimensional ℝ E) :
    ¬ FiniteDimensional ℝ (LinearMap.range (block A B).toLinearMap) := by
  let L := (block A B).toLinearMap
  let R := LinearMap.range L
  let G : R × R →ₗ[ℝ] E :=
    (LinearMap.fst ℝ E E).comp (R.subtype.comp (LinearMap.fst ℝ R R)) +
    (LinearMap.snd ℝ E E).comp (R.subtype.comp (LinearMap.snd ℝ R R))
  have hg : Function.Surjective G := by
    intro x
    exact ⟨(L.rangeRestrict (x, 0), L.rangeRestrict (0, x)), block_recover A B x⟩
  intro h
  letI : FiniteDimensional ℝ R := h
  exact hE (FiniteDimensional.of_surjective G hg)

end Operators

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direct-sum real inner product. -/
def pairing (x y : E × E) : ℝ := inner ℝ x.1 y.1 + inner ℝ x.2 y.2

theorem block_symmetric {A B : E →L[ℝ] E}
    (ha : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y))
    (hb : ∀ x y, inner ℝ (B x) y = inner ℝ x (B y)) (x y : E × E) :
    pairing (block A B x) y = pairing x (block A B y) := by
  simp only [pairing, block_apply, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, ha, hb]
  ring

end Pairing

/-- info: 'RiemannResearch.Analysis.ProjectionDilation.block'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block

/-- info: 'RiemannResearch.Analysis.ProjectionDilation.block_apply'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_apply

/-- info: 'RiemannResearch.Analysis.ProjectionDilation.continuous_block'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_block

/-- info: 'RiemannResearch.Analysis.ProjectionDilation.block_base_idempotent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_base_idempotent

/-- info: 'RiemannResearch.Analysis.ProjectionDilation.block_recover'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_recover

/-- info: 'RiemannResearch.Analysis.ProjectionDilation.block_infinite'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_infinite

/-- info: 'RiemannResearch.Analysis.ProjectionDilation.pairing'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairing

/-- info: 'RiemannResearch.Analysis.ProjectionDilation.block_symmetric'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_symmetric

end RiemannResearch.Analysis.ProjectionDilation
