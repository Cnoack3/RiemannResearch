import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Testing support preservation on a cyclic vector

Suzuki, *A canonical system of differential equations arising from the Riemann
zeta-function*, Theorem 2.2 (https://arxiv.org/abs/1204.1827), characterizes
innerness by preservation of a support subspace. The lemmas here give the
abstract cyclic-vector reduction. They assume no facts about a Mellin multiplier
or about the Riemann zeta function.
-/

namespace RiemannResearch.Analysis.CyclicSupport

section Normed

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A bounded map commuting with a family that preserves a cyclic subspace
preserves the entire subspace exactly when it takes the cyclic vector into it. -/
theorem preserves_iff_seed_mem
    (V : Submodule 𝕜 E) (D : ι → E →L[𝕜] E) (U : E →L[𝕜] E) (v : E)
    (hv : v ∈ V)
    (hcyclic : (Submodule.span 𝕜 (Set.range fun a => D a v)).topologicalClosure = V)
    (hD : ∀ a x, x ∈ V → D a x ∈ V)
    (hcomm : ∀ a x, U (D a x) = D a (U x)) :
    (∀ x, x ∈ V → U x ∈ V) ↔ U v ∈ V := by
  constructor
  · exact fun h => h v hv
  · intro huv
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range fun a => D a v)
    let W : Submodule 𝕜 E := V.comap U.toLinearMap
    have hV : IsClosed (V : Set E) := by
      rw [← hcyclic]
      exact S.isClosed_topologicalClosure
    have hW : IsClosed (W : Set E) := hV.preimage U.continuous
    have hSW : S ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change U (D a v) ∈ V
      rw [hcomm a v]
      exact hD a (U v) huv
    have hVW : V ≤ W := by
      rw [← hcyclic]
      exact S.topologicalClosure_minimal hSW hW
    exact fun _ hx => hVW hx

end Normed

section InnerProduct

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The one-vector test expressed as squared norm of its orthogonal residual. -/
theorem preserves_iff_seed_residual_sq_eq_zero
    (V : Submodule 𝕜 E) [V.HasOrthogonalProjection]
    (D : ι → E →L[𝕜] E) (U : E →L[𝕜] E) (v : E)
    (hv : v ∈ V)
    (hcyclic : (Submodule.span 𝕜 (Set.range fun a => D a v)).topologicalClosure = V)
    (hD : ∀ a x, x ∈ V → D a x ∈ V)
    (hcomm : ∀ a x, U (D a x) = D a (U x)) :
    (∀ x, x ∈ V → U x ∈ V) ↔ ‖U v - V.starProjection (U v)‖ ^ 2 = 0 := by
  rw [preserves_iff_seed_mem V D U v hv hcyclic hD hcomm]
  constructor
  · intro hu
    rw [Submodule.starProjection_eq_self_iff.mpr hu, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
  · intro h
    exact Submodule.starProjection_eq_self_iff.mp
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm

/-- An approximant with image in the subspace bounds the residual by its
distance to the input times the norm of the residual operator. -/
theorem residual_le_of_image_mem
    (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] (U : E →L[𝕜] E)
    (x y : E) (hy : U y ∈ V) :
    ‖U x - V.starProjection (U x)‖ ≤
      ‖(ContinuousLinearMap.id 𝕜 E - V.starProjection).comp U‖ * ‖x - y‖ := by
  let R : E →L[𝕜] E := (ContinuousLinearMap.id 𝕜 E - V.starProjection).comp U
  have hRy : R y = 0 := by
    change U y - V.starProjection (U y) = 0
    rw [Submodule.starProjection_eq_self_iff.mpr hy, sub_self]
  change ‖R x‖ ≤ ‖R‖ * ‖x - y‖
  calc
    ‖R x‖ = ‖R (x - y)‖ := by rw [map_sub, hRy, sub_zero]
    _ ≤ ‖R‖ * ‖x - y‖ := R.le_opNorm _

end InnerProduct

end RiemannResearch.Analysis.CyclicSupport
