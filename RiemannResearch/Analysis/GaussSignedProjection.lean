import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonal projections for a square-zero partial isometry

Source: DirichletFockKernel.md §6. These are the real projections of
the symmetrized signed statistic. The local arithmetic assertions for
the full Gauss support are separate from this operator calculation.
-/
noncomputable section
namespace RiemannResearch.Analysis.GaussSignedProjection
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def pos (T : V →ₗ[ℝ] V) (x : V) : V := (1/2 : ℝ) • (T (T x) + T x)
def neg (T : V →ₗ[ℝ] V) (x : V) : V := (1/2 : ℝ) • (T (T x) - T x)

theorem cubic (B D : V →ₗ[ℝ] V)
    (hB : ∀ x, B (B x) = 0) (hD : ∀ x, D (D x) = 0)
    (hBD : ∀ x, B (D (B x)) = B x) (hDB : ∀ x, D (B (D x)) = D x) (x : V) :
    (B + D) ((B + D) ((B + D) x)) = (B + D) x := by
  simp only [LinearMap.add_apply, map_add, hB, hD, map_zero, hBD, hDB, zero_add, add_zero]

variable (T : V →ₗ[ℝ] V) (hc : ∀ x, T (T (T x)) = T x)
include hc

theorem eigen (x : V) : T (pos T x) = pos T x ∧ T (neg T x) = -neg T x := by
  simp only [pos, neg, map_smul, map_add, map_sub, hc]
  constructor <;> module

theorem projectors (x : V) :
    pos T (pos T x) = pos T x ∧ neg T (neg T x) = neg T x ∧
    pos T (neg T x) = 0 ∧ neg T (pos T x) = 0 := by
  have he := eigen T hc x
  generalize hx : pos T x = u at he ⊢
  generalize hy : neg T x = v at he ⊢
  simp only [pos, neg, he.1, he.2, map_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

theorem orthogonal (hs : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)) (x y : V) :
    inner ℝ (pos T x) (neg T y) = 0 := by
  have h := hs (pos T x) (neg T y)
  rw [(eigen T hc x).1, (eigen T hc y).2, inner_neg_right] at h
  linarith

theorem energy (hs : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)) (x : V) :
    ‖pos T x‖^2 - ‖neg T x‖^2 = inner ℝ x (T x) := by
  have h1 : inner ℝ (T (T x)) (T x) = inner ℝ x (T x) := by
    rw [hs, hs, hc]
  have h2 : inner ℝ (T x) (T (T x)) = inner ℝ x (T x) := by rw [hs, hc]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [pos, neg, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, h1, h2]
  ring

end RiemannResearch.Analysis.GaussSignedProjection
