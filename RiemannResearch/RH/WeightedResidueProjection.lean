import RiemannResearch.Analysis.WeightedProjectionCertificates
import RiemannResearch.RH.ResidueOrthonormalCoordinates

/-!
# Weighted ambient operators for the actual residue modes

This instantiates the generic operator with the existing residue Gram--Schmidt
family.  The full closed residue span is preserved.  The zero projection of
the actual target is the existing limiting residual.

The existing repository proves that residue-span saturation implies RH.
Accordingly the arithmetic conclusions below are implications.  No converse
from RH to residue-span saturation is introduced.
-/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto.WeightedResidueProjection

open CoefficientStabilization
open RiemannResearch.Analysis.WeightedProjectionSupport

abbrev residueWeightedOperator (w : ℕ → ℝ) : ThresholdHilbert →L[ℝ] ThresholdHilbert :=
  weightedOperator residueMode w

abbrev residueZeroProjection (w : ℕ → ℝ) : ThresholdHilbert →L[ℝ] ThresholdHilbert :=
  zeroProjection residueMode w

theorem residueMode_closedSpan : closedSpan residueMode = closedSpace :=
  residueMode_closedSpace

theorem residueWeightedOperator_ker (w : ℕ → ℝ)
    (hw : Summable w) (hwpos : ∀ i, 0 < w i) :
    (residueWeightedOperator w).ker = closedSpaceᗮ := by
  rw [residueWeightedOperator,
    weightedOperator_ker residueMode w residueMode_orthonormal hw hwpos,
    residueMode_closedSpan]

theorem residueWeightedOperator_range_closure (w : ℕ → ℝ)
    (hw : Summable w) (hwpos : ∀ i, 0 < w i) :
    (residueWeightedOperator w).range.topologicalClosure = closedSpace := by
  rw [residueWeightedOperator,
    weightedOperator_range_closure residueMode w residueMode_orthonormal hw hwpos,
    residueMode_closedSpan]

/-- Positive weights do not change the actual limiting obstruction. -/
theorem residueZeroProjection_one_eq_limitResidual (w : ℕ → ℝ)
    (hw : Summable w) (hwpos : ∀ i, 0 < w i) :
    residueZeroProjection w hilbertOne = limitResidual := by
  rw [residueZeroProjection,
    zeroProjection_eq_complement residueMode w residueMode_orthonormal hw hwpos]
  change hilbertOne - (closedSpan residueMode).starProjection hilbertOne = limitResidual
  have hp : (closedSpan residueMode).starProjection = closedSpace.starProjection :=
    Submodule.starProjection.congr_simp _ _ residueMode_closedSpan
  rw [hp]
  rfl

theorem residueZeroProjection_one_eq_zero_iff (w : ℕ → ℝ)
    (hw : Summable w) (hwpos : ∀ i, 0 < w i) :
    residueZeroProjection w hilbertOne = 0 ↔ hilbertOne ∈ closedSpace := by
  rw [residueZeroProjection,
    zeroProjection_apply_eq_zero_iff residueMode w residueMode_orthonormal hw hwpos,
    residueMode_closedSpan]

theorem riemannHypothesis_of_residueZeroProjection (w : ℕ → ℝ)
    (hw : Summable w) (hwpos : ∀ i, 0 < w i)
    (hzero : residueZeroProjection w hilbertOne = 0) : RiemannHypothesis :=
  riemannHypothesis_of_mode_parseval
    (mode_parseval_iff_one_mem.mpr
      ((residueZeroProjection_one_eq_zero_iff w hw hwpos).mp hzero))

/-- An arithmetic vanishing estimate for the actual finite certificates is
still required.  The operator construction alone does not supply it. -/
theorem riemannHypothesis_of_residueFiniteCertificate_upperBounds
    (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (s : ℕ → Finset ℕ) (eta bound : ℕ → ℝ) (heta : ∀ n, 0 < eta n)
    (hupper : ∀ n, finiteCertificate residueMode w hilbertOne (s n) (eta n) ≤ bound n)
    (hvanish : Tendsto bound atTop (𝓝 0)) : RiemannHypothesis := by
  have hm := membership_of_finiteCertificate_upperBounds residueMode w
    residueMode_orthonormal hw0 hilbertOne s eta bound heta hupper hvanish
  rw [residueMode_closedSpan] at hm
  exact riemannHypothesis_of_mode_parseval (mode_parseval_iff_one_mem.mpr hm)

theorem residueZeroProjection_norm_sq_pos_of_not_RH (w : ℕ → ℝ)
    (hw : Summable w) (hwpos : ∀ i, 0 < w i) (hnot : ¬ RiemannHypothesis) :
    0 < ‖residueZeroProjection w hilbertOne‖ ^ 2 := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hz
  exact hnot (riemannHypothesis_of_residueZeroProjection w hw hwpos hz)

end RiemannResearch.RH.Pareto.WeightedResidueProjection
