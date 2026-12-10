import RiemannResearch.Analysis.WeightedHilbertBasisProjection
import RiemannResearch.RH.CenteredMeanSquarefreeConverse
import RiemannResearch.RH.QSquarefreeResidueBasis

/-!
# Zero projection of the actual weighted Q legal modes

Source: Section 6 of the user-provided agenda and the repository's
squarefree closure criterion. The operator acts on the ambient physical
Q Hilbert space, and its zero projection measures the approximation
defect of the unit in that same space.
-/

noncomputable section
namespace RiemannResearch.RH.WeightedLegalZeroProjection

open Analysis.WeightedProjection
open ZetaTwoHilbert ZetaTwoProbability QSquarefreeResidueBasis

/-- The ambient Q residual-vector criterion for every strictly positive
weighting of the actual orthonormal squarefree dictionary. -/
theorem weighted_zero_projection_criterion (w : ResidueIndex → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 1) (hpos : ∀ i, 0 < w i) :
    RiemannHypothesis ↔
      (weightedOperator residueHilbertBasis w hw).ker.starProjection qOne = 0 := by
  rw [zeroProjection_apply_eq_zero_iff residueHilbertBasis w hw hpos,
    QSquarefreeCapacity.optimizer_closure_eq_squarefree_closure]
  exact Pareto.PrimePowerSchur.CenteredMeanSnake.riemannHypothesis_iff_squarefreeClosure.trans
    qSquarefreeClosure_iff_paretoSquarefreeClosure.symm

/-- The same criterion in the physical squared norm. -/
theorem weighted_zero_projection_energy_criterion (w : ResidueIndex → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 1) (hpos : ∀ i, 0 < w i) :
    RiemannHypothesis ↔
      ‖(weightedOperator residueHilbertBasis w hw).ker.starProjection qOne‖ ^ 2 = 0 := by
  rw [sq_eq_zero_iff, norm_eq_zero, weighted_zero_projection_criterion w hw hpos]

end RiemannResearch.RH.WeightedLegalZeroProjection
