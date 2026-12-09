import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Range and residual of a synthesis projection. Source: the normal equations for the inverse-Gram projection in RiemannResearch.RH.MellinFrequencyKernel. -/

noncomputable section

namespace RiemannResearch.Analysis.InverseGram

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable [CompleteSpace F]

/-- The physical operator formed from synthesis and a coefficient operator. -/
def gramProjection (U : F →L[𝕜] E) (R : F →L[𝕜] F) : E →L[𝕜] E :=
  U.comp (R.comp U.adjoint)

theorem gramProjection_idempotent (U : F →L[𝕜] E) (R : F →L[𝕜] F)
    (h : ∀ v : F, R (U.adjoint (U v)) = v) (x : E) :
    gramProjection U R (gramProjection U R x) = gramProjection U R x := by
  change U (R (U.adjoint (U (R (U.adjoint x))))) = U (R (U.adjoint x))
  rw [h]

theorem gramProjection_range (U : F →L[𝕜] E) (R : F →L[𝕜] F)
    (h : ∀ v : F, R (U.adjoint (U v)) = v) :
    (gramProjection U R).range = U.range := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨R (U.adjoint y), rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨U v, ?_⟩
    change U (R (U.adjoint (U v))) = U v
    rw [h]

/-- The normal equations put the residual in the orthogonal complement. -/
theorem gramProjection_residual (U : F →L[𝕜] E) (R : F →L[𝕜] F)
    (h : ∀ v : F, U.adjoint (U (R v)) = v) (x : E) :
    x - gramProjection U R x ∈ U.rangeᗮ := by
  rw [U.orthogonal_range]
  change U.adjoint (x - U (R (U.adjoint x))) = 0
  rw [map_sub, h, sub_self]

end RiemannResearch.Analysis.InverseGram
