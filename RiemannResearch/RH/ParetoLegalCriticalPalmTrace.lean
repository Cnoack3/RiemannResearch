import RiemannResearch.RH.ParetoLegalCriticalPalmContraction
import RiemannResearch.RH.ParetoLegalCriticalPalmDiagonal

/-! Identification of the common finite window traces with the previously
defined actual legal and reduced-Palm spatial diagonals. -/
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder
namespace RiemannResearch.RH.Pareto.ResidueMellin
open ProbabilityTheory.ContinuousProjectionDPP

private def projMatrix {N : ℕ} (S : Submodule ℂ (ClassFiber N)) : Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toMatrix (PiLp.basisFun 2 ℂ (Fin N)) (PiLp.basisFun 2 ℂ (Fin N))
    S.starProjection.toLinearMap

private theorem projMatrix_apply {N : ℕ} (S : Submodule ℂ (ClassFiber N)) (v : ClassFiber N)
    (r : Fin N) : (∑ s, projMatrix S r s * v s) = S.starProjection v r := by
  exact congrFun (LinearMap.toMatrix_mulVec_repr (PiLp.basisFun 2 ℂ (Fin N))
    (PiLp.basisFun 2 ℂ (Fin N)) S.starProjection.toLinearMap v) r

private theorem inner_proj_proj {N : ℕ} (S : Submodule ℂ (ClassFiber N))
    (x y : ClassFiber N) :
    inner ℂ (S.starProjection x) (S.starProjection y) = inner ℂ x (S.starProjection y) := by
  rw [S.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem y)]

private theorem classWindowRepresentative_eq_mul (N : ℕ) (c : ℝ) (I : Set ℝ)
    (S : Submodule ℂ (ClassFiber N)) :
    classWindowRepresentative N c I S =
      CFC.sqrt (actualClassWindowGram N c I) * (projMatrix S * CFC.sqrt (actualClassWindowGram N c I)) := by
  let B := actualClassWindowGram N c I
  let H := CFC.sqrt B
  have hH : Hᴴ = H := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  change _ = H * (projMatrix S * H)
  nth_rw 1 [← hH]
  ext i j
  rw [classWindowRepresentative, Matrix.gram_apply, inner_proj_proj, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  change S.starProjection (classWindowRootColumn N c I j) r * star (H r i) =
    star (H r i) * (projMatrix S * H) r j
  rw [← projMatrix_apply, Matrix.mul_apply, mul_comm]
  rfl

private def projectedCross {N : ℕ} (S : Submodule ℂ (ClassFiber N)) (c : ℝ)
    (r s : Fin N) (x : ℝ) : ℂ :=
  projMatrix S r s * (star (unfoldedClassFeature N c s x) * unfoldedClassFeature N c r x)

private theorem projectedCross_integrable {N : ℕ} (S : Submodule ℂ (ClassFiber N)) (c : ℝ)
    (r s : Fin N) : Integrable (projectedCross S c r s) :=
  (integrable_cross_of_memLp (unfoldedClassFeature N c) (unfoldedClassFeature_memLp N c) s r).const_mul _

private theorem projectedDiagonal_sum {N : ℕ} (S : Submodule ℂ (ClassFiber N)) (c x : ℝ) :
    inner ℂ (S.starProjection (chartClassVector N c x)) (S.starProjection (chartClassVector N c x)) =
      ∑ r, ∑ s, projectedCross S c r s x := by
  rw [inner_proj_proj, EuclideanSpace.inner_eq_star_dotProduct]
  apply Finset.sum_congr rfl
  intro r _
  change S.starProjection (chartClassVector N c x) r * star (chartClassVector N c x r) = _
  rw [← projMatrix_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp only [projectedCross, unfoldedClassFeature, star_star, mul_assoc]

theorem classWindowRepresentative_trace_real (N : ℕ) (c : ℝ) (I : Set ℝ)
    (S : Submodule ℂ (ClassFiber N)) :
    (classWindowRepresentative N c I S).trace.re =
      ∫ x in I, (inner ℂ (S.starProjection (chartClassVector N c x))
        (S.starProjection (chartClassVector N c x))).re := by
  let B := actualClassWindowGram N c I
  let H := CFC.sqrt B
  have hsq : H * H = B := by
    rw [← pow_two]
    exact CFC.sq_sqrt B (actualClassWindowGram_posSemidef N c I).nonneg
  have hentry (r s : Fin N) :
      projMatrix S r s * B s r = ∫ x in I, projectedCross S c r s x := by
    exact (integral_const_mul (projMatrix S r s)
      (fun x => star (unfoldedClassFeature N c s x) * unfoldedClassFeature N c r x)).symm
  have hs (r : Fin N) : Integrable (fun x => ∑ s, projectedCross S c r s x) :=
    integrable_finsetSum _ (fun s _ => projectedCross_integrable S c r s)
  have hs' : Integrable (fun x => ∑ r, ∑ s, projectedCross S c r s x) :=
    integrable_finsetSum _ (fun r _ => hs r)
  have hd : (classWindowRepresentative N c I S).trace =
      ∫ x in I, ∑ r, ∑ s, projectedCross S c r s x := by
    rw [classWindowRepresentative_eq_mul, Matrix.trace_mul_comm]
    change ((projMatrix S * H) * H).trace = _
    rw [Matrix.mul_assoc, hsq]
    change (∑ r, ∑ s, projMatrix S r s * B s r) = _
    rw [integral_finsetSum _ (fun r _ => (hs r).integrableOn)]
    apply Finset.sum_congr rfl
    intro r _
    rw [integral_finsetSum _ (fun s _ => (projectedCross_integrable S c r s).integrableOn)]
    exact Finset.sum_congr rfl fun s _ => hentry r s
  rw [hd]
  calc
    _ = ∫ x in I, (∑ r, ∑ s, projectedCross S c r s x).re :=
      (integral_re (μ := volume.restrict I) hs'.integrableOn).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => congrArg Complex.re
      (projectedDiagonal_sum S c x).symm)

theorem actualLegalWindow_trace (N : ℕ) (c : ℝ) (I : Set ℝ) :
    (classWindowRepresentative N c I (complexLegalClassSpace N)).trace.re =
      ∫ x in I, legalQuotientDiagonal N c x := by
  rw [classWindowRepresentative_trace_real]
  exact integral_congr_ae (Filter.Eventually.of_forall (legalClassKernel_diag_eq_legalQuotientDiagonal N c))

theorem actualPalmWindow_trace (N : ℕ) (c : ℝ) (I : Set ℝ) :
    (classWindowRepresentative N c I (palmClassSpace N c)).trace.re =
      ∫ x in I, (palmAtOrigin (unfoldedResidueKernel N c) x x).re := by
  rw [classWindowRepresentative_trace_real]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    congrArg Complex.re (palmClassSpace_inner N c x x))

end RiemannResearch.RH.Pareto.ResidueMellin
