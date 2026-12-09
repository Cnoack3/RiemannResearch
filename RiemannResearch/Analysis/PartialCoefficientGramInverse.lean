import RiemannResearch.Analysis.CoefficientGramInverse
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The inverse of the coefficient Gram, packaged on its actual domain.
Its self-adjointness includes equality of domains, not only symmetry. -/

noncomputable section

namespace RiemannResearch.Analysis.CoefficientGramInverse

variable {𝕜 E H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Package the existing inverse on the Gram range as a partial operator. -/
def partialGramInverse (S : E →L[𝕜] H) (hi : Function.Injective S) : E →ₗ.[𝕜] E where
  domain := (coefficientGram S).range
  toFun := inverseOnRange S hi

theorem partialGramInverse_dense_domain (S : E →L[𝕜] H) (hi : Function.Injective S) :
    Dense ((partialGramInverse S hi).domain : Set E) := coefficientGram_dense S hi

theorem partialGramInverse_on_image (S : E →L[𝕜] H) (hi : Function.Injective S) (x : E) :
    partialGramInverse S hi ⟨coefficientGram S x, ⟨x, rfl⟩⟩ = x :=
  inverseOnRange_apply_image S hi x

theorem gram_after_partialInverse (S : E →L[𝕜] H) (hi : Function.Injective S)
    (y : (partialGramInverse S hi).domain) :
    coefficientGram S (partialGramInverse S hi y) = (y : E) := by
  obtain ⟨v, hv⟩ := (show ∃ v, coefficientGram S v = (y : E) from y.property)
  have he : y = ⟨coefficientGram S v, ⟨v, rfl⟩⟩ := Subtype.ext hv.symm
  rw [he, partialGramInverse_on_image]

private theorem gram_inner_symmetry (S : E →L[𝕜] H) (x y : E) :
    inner 𝕜 (coefficientGram S x) y = inner 𝕜 x (coefficientGram S y) := by
  have h := (coefficientGram S).adjoint_inner_left y x
  rw [coefficientGram_adjoint S] at h
  exact h

private theorem inverse_formal_selfadjoint (S : E →L[𝕜] H) (hi : Function.Injective S) :
    (partialGramInverse S hi).IsFormalAdjoint (partialGramInverse S hi) := by
  intro u v
  calc
    inner 𝕜 (partialGramInverse S hi u) (v : E) =
        inner 𝕜 (partialGramInverse S hi u)
          (coefficientGram S (partialGramInverse S hi v)) := by
      rw [gram_after_partialInverse]
    _ = inner 𝕜 (coefficientGram S (partialGramInverse S hi u))
          (partialGramInverse S hi v) := (gram_inner_symmetry S _ _).symm
    _ = inner 𝕜 (u : E) (partialGramInverse S hi v) := by
      rw [gram_after_partialInverse]

/-- Testing against Gx recovers an adjoint-domain vector from its adjoint value. -/
private theorem gram_after_partialInverse_adjoint (S : E →L[𝕜] H) (hi : Function.Injective S)
    (y : (partialGramInverse S hi).adjoint.domain) :
    coefficientGram S ((partialGramInverse S hi).adjoint y) = (y : E) := by
  apply ext_inner_right 𝕜
  intro x
  calc
    inner 𝕜 (coefficientGram S ((partialGramInverse S hi).adjoint y)) x =
        inner 𝕜 ((partialGramInverse S hi).adjoint y) (coefficientGram S x) :=
      gram_inner_symmetry S _ _
    _ = inner 𝕜 (y : E)
          (partialGramInverse S hi ⟨coefficientGram S x, ⟨x, rfl⟩⟩) :=
      LinearPMap.adjoint_isFormalAdjoint (partialGramInverse_dense_domain S hi)
        y ⟨coefficientGram S x, ⟨x, rfl⟩⟩
    _ = inner 𝕜 (y : E) x := by rw [partialGramInverse_on_image]

/-- Self-adjointness of the inverse as a partially defined Hilbert operator. -/
theorem partialGramInverse_selfadjoint (S : E →L[𝕜] H) (hi : Function.Injective S) :
    IsSelfAdjoint (partialGramInverse S hi) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.ext
  · ext y
    constructor
    · intro h
      exact ⟨(partialGramInverse S hi).adjoint ⟨y, h⟩,
        gram_after_partialInverse_adjoint S hi ⟨y, h⟩⟩
    · intro h
      refine LinearPMap.mem_adjoint_domain_of_exists y
        ⟨partialGramInverse S hi ⟨y, h⟩, ?_⟩
      exact inverse_formal_selfadjoint S hi ⟨y, h⟩
  · intro y hyAdj hy
    apply coefficientGram_injective S hi
    exact (gram_after_partialInverse_adjoint S hi ⟨y, hyAdj⟩).trans
      (gram_after_partialInverse S hi ⟨y, hy⟩).symm

/-- Exact positive quadratic form on the actual inverse domain. -/
theorem partialGramInverse_quadratic (S : E →L[𝕜] H) (hi : Function.Injective S)
    (y : (partialGramInverse S hi).domain) :
    RCLike.re (inner 𝕜 (y : E) (partialGramInverse S hi y)) =
      ‖S (partialGramInverse S hi y)‖ ^ 2 := by
  calc
    _ = RCLike.re (inner 𝕜 (coefficientGram S (partialGramInverse S hi y))
          (partialGramInverse S hi y)) := by rw [gram_after_partialInverse]
    _ = _ := (S.apply_norm_sq_eq_inner_adjoint_left _).symm

theorem partialGramInverse_strict_positive (S : E →L[𝕜] H) (hi : Function.Injective S)
    (y : (partialGramInverse S hi).domain) (hy : (y : E) ≠ 0) :
    0 < RCLike.re (inner 𝕜 (y : E) (partialGramInverse S hi y)) := by
  rw [partialGramInverse_quadratic]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hs
  have hz : partialGramInverse S hi y = 0 := hi (hs.trans (map_zero S).symm)
  apply hy
  calc
    (y : E) = coefficientGram S (partialGramInverse S hi y) :=
      (gram_after_partialInverse S hi y).symm
    _ = 0 := by rw [hz, map_zero]

end RiemannResearch.Analysis.CoefficientGramInverse
