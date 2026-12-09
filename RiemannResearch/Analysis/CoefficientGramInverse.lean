import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach

/-! Coefficient Gram operators and the domain of their inverse. -/

noncomputable section

open Filter
open scoped Topology

namespace RiemannResearch.Analysis.CoefficientGramInverse

variable {𝕜 E H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Gram on coefficient space for a bounded Hilbert synthesis map. -/
def coefficientGram (S : E →L[𝕜] H) : E →L[𝕜] E := S.adjoint.comp S

theorem coefficientGram_adjoint (S : E →L[𝕜] H) :
    (coefficientGram S).adjoint = coefficientGram S := by
  simp [coefficientGram]

theorem coefficientGram_injective (S : E →L[𝕜] H) (hi : Function.Injective S) :
    Function.Injective (coefficientGram S) :=
  S.adjoint_comp_self_injective_iff.mpr hi

theorem coefficientGram_dense (S : E →L[𝕜] H) (hi : Function.Injective S) :
    Dense ((coefficientGram S).range : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
    coefficientGram_adjoint]
  apply LinearMap.ker_eq_bot.mpr
  exact coefficientGram_injective S hi

/-- Small synthesis images give small Gram images without a rate assumption. -/
theorem coefficientGram_tendsto_zero (S : E →L[𝕜] H) (e : ℕ → E)
    (hs : Tendsto (fun n => ‖S (e n)‖) atTop (𝓝 0)) :
    Tendsto (fun n => coefficientGram S (e n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => S (e n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hs
  change Tendsto (fun n => S.adjoint (S (e n))) atTop (𝓝 0)
  simpa only [Function.comp_def, map_zero] using (S.adjoint.continuous.tendsto 0).comp he

/-- Even on the algebraic range there is no norm estimate for an inverse. -/
theorem coefficientGram_no_inverse_bound (S : E →L[𝕜] H) (e : ℕ → E)
    (hu : ∀ n, ‖e n‖ = 1) (hs : Tendsto (fun n => ‖S (e n)‖) atTop (𝓝 0)) :
    ¬ ∃ C : ℝ, ∀ x : E, ‖x‖ ≤ C * ‖coefficientGram S x‖ := by
  rintro ⟨C, hC⟩
  have hg : Tendsto (fun n => ‖coefficientGram S (e n)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (coefficientGram_tendsto_zero S e hs)
  have hl : Tendsto (fun n => C * ‖coefficientGram S (e n)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hg
  obtain ⟨n, hn⟩ := (hl.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)).exists
  have hlow : 1 ≤ C * ‖coefficientGram S (e n)‖ := by
    simpa only [hu n] using hC (e n)
  exact (not_lt_of_ge hlow) hn

theorem coefficientGram_not_surjective (S : E →L[𝕜] H) (hi : Function.Injective S)
    (e : ℕ → E) (hu : ∀ n, ‖e n‖ = 1)
    (hs : Tendsto (fun n => ‖S (e n)‖) atTop (𝓝 0)) :
    ¬ Function.Surjective (coefficientGram S) := by
  intro hsur
  have hk : (coefficientGram S).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr (coefficientGram_injective S hi)
  have hr : (coefficientGram S).range = ⊤ := LinearMap.range_eq_top.mpr hsur
  let B := ContinuousLinearEquiv.ofBijective (coefficientGram S) hk hr
  apply coefficientGram_no_inverse_bound S e hu hs
  refine ⟨‖(B.symm : E →L[𝕜] E)‖, fun x => ?_⟩
  calc
    ‖x‖ = ‖B.symm (B x)‖ := by rw [B.symm_apply_apply]
    _ ≤ ‖(B.symm : E →L[𝕜] E)‖ * ‖B x‖ := (B.symm : E →L[𝕜] E).le_opNorm _
    _ = _ := rfl

theorem coefficientGram_range_not_closed (S : E →L[𝕜] H) (hi : Function.Injective S)
    (e : ℕ → E) (hu : ∀ n, ‖e n‖ = 1)
    (hs : Tendsto (fun n => ‖S (e n)‖) atTop (𝓝 0)) :
    ¬ IsClosed ((coefficientGram S).range : Set E) := by
  intro hc
  have hfull : ((coefficientGram S).range : Set E) = Set.univ :=
    hc.closure_eq.symm.trans (dense_iff_closure_eq.mp (coefficientGram_dense S hi))
  apply coefficientGram_not_surjective S hi e hu hs
  intro x
  have hx : x ∈ ((coefficientGram S).range : Set E) := by
    rw [hfull]
    exact Set.mem_univ x
  exact LinearMap.mem_range.mp hx

/-- The unbounded inverse is canonically defined on the actual range. -/
def inverseOnRange (S : E →L[𝕜] H) (hi : Function.Injective S) :
    (coefficientGram S).range →ₗ[𝕜] E :=
  (LinearEquiv.ofInjective (coefficientGram S).toLinearMap
    (coefficientGram_injective S hi)).symm.toLinearMap

theorem inverseOnRange_apply_image (S : E →L[𝕜] H) (hi : Function.Injective S) (x : E) :
    inverseOnRange S hi ⟨coefficientGram S x, ⟨x, rfl⟩⟩ = x :=
  (LinearEquiv.ofInjective (coefficientGram S).toLinearMap
    (coefficientGram_injective S hi)).symm_apply_apply x

theorem inverseOnRange_unbounded (S : E →L[𝕜] H) (hi : Function.Injective S)
    (e : ℕ → E) (hu : ∀ n, ‖e n‖ = 1)
    (hs : Tendsto (fun n => ‖S (e n)‖) atTop (𝓝 0)) :
    ¬ ∃ C : ℝ, ∀ y : (coefficientGram S).range, ‖inverseOnRange S hi y‖ ≤ C * ‖y‖ := by
  rintro ⟨C, hC⟩
  apply coefficientGram_no_inverse_bound S e hu hs
  refine ⟨C, fun x => ?_⟩
  calc
    ‖x‖ = ‖inverseOnRange S hi ⟨coefficientGram S x, ⟨x, rfl⟩⟩‖ := by
      rw [inverseOnRange_apply_image]
    _ ≤ C * ‖coefficientGram S x‖ := hC ⟨coefficientGram S x, ⟨x, rfl⟩⟩

/-- The natural domain of the inverse-Gram sandwich. The residual belongs
to the orthogonal complement of the physical synthesis range. -/
theorem adjoint_mem_gram_range_iff (S : E →L[𝕜] H) (f : H) :
    S.adjoint f ∈ (coefficientGram S).range ↔
      ∃ c : E, f - S c ∈ S.rangeᗮ := by
  rw [S.orthogonal_range]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change S.adjoint (f - S c) = 0
    rw [map_sub, sub_eq_zero]
    exact hc.symm
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change S.adjoint (S c) = S.adjoint f
    change S.adjoint (f - S c) = 0 at hc
    rw [map_sub, sub_eq_zero] at hc
    exact hc.symm

/-- On this domain, the sandwich recovers the physical component of any
orthogonal decomposition of the measurement vector. -/
theorem inverseGram_sandwich_eq (S : E →L[𝕜] H) (hi : Function.Injective S)
    (f : H) (hf : S.adjoint f ∈ (coefficientGram S).range)
    (c : E) (hc : f - S c ∈ S.rangeᗮ) :
    S (inverseOnRange S hi ⟨S.adjoint f, hf⟩) = S c := by
  rw [S.orthogonal_range] at hc
  change S.adjoint (f - S c) = 0 at hc
  rw [map_sub, sub_eq_zero] at hc
  have hy : (⟨S.adjoint f, hf⟩ : (coefficientGram S).range) =
      ⟨coefficientGram S c, ⟨c, rfl⟩⟩ := Subtype.ext hc
  rw [hy, inverseOnRange_apply_image]

theorem inverseGram_sandwich_residual (S : E →L[𝕜] H) (hi : Function.Injective S)
    (f : H) (hf : S.adjoint f ∈ (coefficientGram S).range) :
    f - S (inverseOnRange S hi ⟨S.adjoint f, hf⟩) ∈ S.rangeᗮ := by
  obtain ⟨c, hc⟩ := (adjoint_mem_gram_range_iff S f).mp hf
  rw [inverseGram_sandwich_eq S hi f hf c hc]
  exact hc

end RiemannResearch.Analysis.CoefficientGramInverse
