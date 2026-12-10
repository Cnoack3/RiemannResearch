import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Positive weighting of an entire Hilbert subspace

Source: Section 6 of the user-provided spectral-projection agenda.
Weighting each coordinate by a strictly positive number preserves the closed
range even when the weights have no positive lower bound.
-/

noncomputable section

namespace RiemannResearch.Analysis.WeightedProjection

open scoped ENNReal ComplexConjugate

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {V : Submodule 𝕜 E} [CompleteSpace V]

private theorem norm_weighted_coord_le (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1)
    (i : ι) (a : 𝕜) : ‖(w i : 𝕜) * a‖ ≤ ‖a‖ := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i).2

/-- The coordinate multiplier on ℓ² for real weights in [0,1]. -/
def diagonal (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) :
    lp (fun _ : ι => 𝕜) 2 →L[𝕜] lp (fun _ : ι => 𝕜) 2 :=
  ({ toFun := fun c => ⟨fun i => (w i : 𝕜) * c i,
       (lp.memℓp c).mono' (fun i => norm_weighted_coord_le w hw i (c i))⟩
     map_add' := by
       intro x y
       ext i
       exact mul_add _ _ _
     map_smul' := by
       intro z x
       ext i
       change (w i : 𝕜) * (z * x i) = z * ((w i : 𝕜) * x i)
       ring } : lp (fun _ : ι => 𝕜) 2 →ₗ[𝕜] lp (fun _ : ι => 𝕜) 2).mkContinuous 1 (by
        intro x
        rw [one_mul]
        exact lp.norm_mono (by norm_num) (fun i => norm_weighted_coord_le w hw i (x i)))

@[simp] theorem diagonal_apply (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1)
    (x : lp (fun _ : ι => 𝕜) 2) (i : ι) :
    diagonal w hw x i = (w i : 𝕜) * x i := rfl

theorem diagonal_norm_le_one (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) :
    ‖diagonal (𝕜 := 𝕜) w hw‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact lp.norm_mono (by norm_num) (fun i => norm_weighted_coord_le w hw i (x i))

private theorem diagonal_adjoint (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) :
    (diagonal (𝕜 := 𝕜) w hw).adjoint = diagonal w hw := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  simp only [diagonal_apply, RCLike.inner_apply, map_mul, RCLike.conj_ofReal]
  ring

private theorem sqrt_weights (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) (i : ι) :
    √(w i) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt (hw i).2⟩

/-- The coefficients of the projection of an ambient vector onto V. -/
def coordinates (b : HilbertBasis ι 𝕜 V) : E →L[𝕜] lp (fun _ : ι => 𝕜) 2 :=
  b.repr.toLinearIsometry.toContinuousLinearMap.comp V.orthogonalProjectionOnto

theorem coordinates_apply (b : HilbertBasis ι 𝕜 V) (x : E) (i : ι) :
    coordinates b x i = inner 𝕜 ((b i : V) : E) x := by
  change b.repr (V.orthogonalProjectionOnto x) i = _
  rw [b.repr_apply_apply]
  change inner 𝕜 ((b i : V) : E) (V.starProjection x) = _
  have h := inner_eq_zero_symm.mp (V.starProjection_inner_eq_zero x (b i : E) (b i).property)
  rw [inner_sub_right, sub_eq_zero] at h
  exact h.symm

variable [CompleteSpace E]

private theorem coordinates_adjoint (b : HilbertBasis ι 𝕜 V) :
    (coordinates b).adjoint =
      V.subtypeL.comp b.repr.symm.toLinearIsometry.toContinuousLinearMap := by
  rw [coordinates, ContinuousLinearMap.adjoint_comp, V.adjoint_orthogonalProjectionOnto]
  congr 1
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  change inner 𝕜 (b.repr.symm u) v = inner 𝕜 u (b.repr v)
  simpa only [b.repr.apply_symm_apply] using (b.repr.inner_map_map (b.repr.symm u) v).symm

private def weightedAnalysis (b : HilbertBasis ι 𝕜 V)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) : E →L[𝕜] lp (fun _ : ι => 𝕜) 2 :=
  (diagonal (fun i => √(w i)) (sqrt_weights w hw)).comp (coordinates b)

/-- The operator on the ambient space, with each legal mode retained at its
specified weight and the orthogonal complement sent to zero. -/
def weightedOperator (b : HilbertBasis ι 𝕜 V) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 1) : E →L[𝕜] E :=
  (weightedAnalysis b w hw).adjoint.comp (weightedAnalysis b w hw)

theorem weightedOperator_positive (b : HilbertBasis ι 𝕜 V) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 1) : (weightedOperator b w hw).IsPositive :=
  (weightedAnalysis b w hw).isPositive_adjoint_comp_self

theorem weightedOperator_adjoint (b : HilbertBasis ι 𝕜 V) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 1) :
    (weightedOperator b w hw).adjoint = weightedOperator b w hw := by
  simp [weightedOperator, ContinuousLinearMap.adjoint_comp]

theorem weightedOperator_norm_le_one (b : HilbertBasis ι 𝕜 V) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 1) : ‖weightedOperator b w hw‖ ≤ 1 := by
  have hc : ‖coordinates b‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖b.repr (V.orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
    rw [b.repr.norm_map, one_mul]
    exact V.norm_orthogonalProjectionOnto_apply_le x
  have ha : ‖weightedAnalysis b w hw‖ ≤ 1 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact mul_le_one₀ (diagonal_norm_le_one _ _) (norm_nonneg _) hc
  rw [weightedOperator, ContinuousLinearMap.norm_adjoint_comp_self]
  exact mul_le_one₀ ha (norm_nonneg _) ha

theorem weightedOperator_eq_coordinates (b : HilbertBasis ι 𝕜 V)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) :
    weightedOperator b w hw =
      (coordinates b).adjoint.comp ((diagonal w hw).comp (coordinates b)) := by
  let D := diagonal (𝕜 := 𝕜) (fun i => √(w i)) (sqrt_weights w hw)
  have hD : D.comp D = diagonal w hw := by
    ext x i
    simp only [D, ContinuousLinearMap.comp_apply, diagonal_apply, ← mul_assoc,
      ← RCLike.ofReal_mul, Real.mul_self_sqrt (hw i).1]
  change (D.comp (coordinates b)).adjoint.comp (D.comp (coordinates b)) = _
  rw [ContinuousLinearMap.adjoint_comp, show D.adjoint = D from diagonal_adjoint _ _]
  simp only [ContinuousLinearMap.comp_assoc, ← hD]

/-- The orthonormal expansion gives the actual operator value in the ambient Hilbert space. -/
theorem weightedOperator_hasSum (b : HilbertBasis ι 𝕜 V)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) (x : E) :
    HasSum (fun i => ((w i : 𝕜) * inner 𝕜 ((b i : V) : E) x) • ((b i : V) : E))
      (weightedOperator b w hw x) := by
  rw [weightedOperator_eq_coordinates, coordinates_adjoint]
  change HasSum _ (↑(b.repr.symm (diagonal w hw (coordinates b x))) : E)
  simpa only [Submodule.subtypeL_apply, map_smul, diagonal_apply, coordinates_apply] using
    V.subtypeL.hasSum (b.hasSum_repr_symm (diagonal w hw (coordinates b x)))

theorem weightedOperator_ker (b : HilbertBasis ι 𝕜 V)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) (hpos : ∀ i, 0 < w i) :
    (weightedOperator b w hw).ker = Vᗮ := by
  rw [weightedOperator, ContinuousLinearMap.ker_adjoint_comp_self]
  ext x
  change weightedAnalysis b w hw x = 0 ↔ x ∈ Vᗮ
  rw [← V.orthogonalProjectionOnto_eq_zero_iff]
  constructor
  · intro hx
    apply b.repr.injective
    ext i
    have hi := congrArg (fun c : lp (fun _ : ι => 𝕜) 2 => c i) hx
    change (↑(√(w i)) : 𝕜) * b.repr (V.orthogonalProjectionOnto x) i = 0 at hi
    have hs : (↑(√(w i)) : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (hpos i)).ne'
    simpa using (mul_eq_zero.mp hi).resolve_left hs
  · intro hx
    simp [weightedAnalysis, coordinates, hx]

theorem weightedOperator_closedRange (b : HilbertBasis ι 𝕜 V)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) (hpos : ∀ i, 0 < w i) :
    (weightedOperator b w hw).range.topologicalClosure = V := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ContinuousLinearMap.orthogonal_range,
    weightedOperator_adjoint, weightedOperator_ker b w hw hpos, Submodule.orthogonal_orthogonal]

/-- The zero eigenspace projection is exactly the complementary legal projection. -/
theorem zeroProjection_eq (b : HilbertBasis ι 𝕜 V)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) (hpos : ∀ i, 0 < w i) :
    (weightedOperator b w hw).ker.starProjection = 1 - V.starProjection := by
  exact (Submodule.starProjection.congr_simp _ _ (weightedOperator_ker b w hw hpos)).trans
    V.starProjection_orthogonal'

theorem zeroProjection_apply_eq_zero_iff (b : HilbertBasis ι 𝕜 V)
    (w : ι → ℝ) (hw : ∀ i, w i ∈ Set.Icc 0 1) (hpos : ∀ i, 0 < w i) (x : E) :
    (weightedOperator b w hw).ker.starProjection x = 0 ↔ x ∈ V := by
  rw [zeroProjection_eq b w hw hpos, sub_apply, one_apply_eq_self,
    sub_eq_zero, eq_comm, V.starProjection_eq_self_iff]

end RiemannResearch.Analysis.WeightedProjection
