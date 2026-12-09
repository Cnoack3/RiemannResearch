import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Dense range of partially defined Hilbert-space operators. Source: the adjoint definition, NIST DLMF §1.18(iii), https://dlmf.nist.gov/1.18. The arithmetic application distinguishes a Mellin Gram inverse from the spatial projection. -/

noncomputable section

namespace RiemannResearch.Analysis.HilbertRange

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The ambient vectors orthogonal to the range are precisely the null vectors
of the Hilbert adjoint, including the adjoint domain condition. -/
theorem partial_range_orthogonal_iff (A : E →ₗ.[𝕜] F)
    (hA : Dense (A.domain : Set E)) (y : F) :
    y ∈ A.toFun.rangeᗮ ↔
      ∃ hy : y ∈ A.adjoint.domain, A.adjoint ⟨y, hy⟩ = 0 := by
  constructor
  · intro hy
    have hz (x : A.domain) :
        inner 𝕜 (0 : E) (x : E) = inner 𝕜 y (A x) := by
      rw [inner_zero_left]
      exact ((A.toFun.range.mem_orthogonal' y).1 hy (A x) ⟨x, rfl⟩).symm
    have hd : y ∈ A.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists y ⟨0, hz⟩
    exact ⟨hd, LinearPMap.adjoint_apply_eq hA ⟨y, hd⟩ hz⟩
  · rintro ⟨hy, hz⟩
    apply (A.toFun.range.mem_orthogonal' y).2
    rintro _ ⟨x, rfl⟩
    have h := LinearPMap.adjoint_isFormalAdjoint hA ⟨y, hy⟩ x
    rw [hz, inner_zero_left] at h
    exact h.symm

variable [CompleteSpace F]

/-- No boundedness or closedness assumption on the original operator. -/
theorem partial_dense_range_iff_adjoint_injective (A : E →ₗ.[𝕜] F)
    (hA : Dense (A.domain : Set E)) :
    Dense (A.toFun.range : Set F) ↔ Function.Injective A.adjoint.toFun := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro hr y hy
    apply Subtype.ext
    exact hr (y : F) ((partial_range_orthogonal_iff A hA (y : F)).2 ⟨y.property, hy⟩)
  · intro hk y hy
    obtain ⟨hd, hz⟩ := (partial_range_orthogonal_iff A hA y).1 hy
    exact congrArg Subtype.val (hk ⟨y, hd⟩ hz)

/-- A self-adjoint, possibly unbounded operator has dense range exactly when
its map from its actual domain is injective. -/
theorem partial_selfadjoint_dense_range_iff (A : E →ₗ.[𝕜] E) (hA : IsSelfAdjoint A) :
    Dense (A.toFun.range : Set E) ↔ Function.Injective A.toFun := by
  have hadj : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  exact (partial_dense_range_iff_adjoint_injective A hA.dense_domain).trans
    (Iff.of_eq (congrArg (fun B : E →ₗ.[𝕜] E => Function.Injective B.toFun) hadj))

end RiemannResearch.Analysis.HilbertRange
