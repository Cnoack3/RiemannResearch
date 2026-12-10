import RiemannResearch.Analysis.PositiveOccupationOperator
import RiemannResearch.Analysis.HilbertNuclearDiagonalBound

/-! # Infinite global trace for nonsummable bounded occupations

Source: the user's harmonic Pareto regularization, 9 December 2026.
This statement uses the extended nuclear norm and avoids the value assigned
by a totalized real `tsum` to a nonsummable occupation sequence.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PositiveOccupation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem operator_traceNorm_eq_top_of_prefix (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (hdiv : Tendsto (fun N => ∑ j ∈ Finset.range N, θ j) atTop atTop) :
    HilbertNuclear.traceNorm (operator v hv θ hθ0 hθ1) = ⊤ :=
  HilbertNuclear.traceNorm_eq_top_of_eigenvalue_prefix v hv
    (operator v hv θ hθ0 hθ1) θ (operator_eigenvector v hv θ hθ0 hθ1) hdiv

theorem operator_traceNorm_eq_top (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (hdiv : ¬ Summable θ) :
    HilbertNuclear.traceNorm (operator v hv θ hθ0 hθ1) = ⊤ :=
  operator_traceNorm_eq_top_of_prefix v hv θ hθ0 hθ1
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hθ0).mp hdiv)

end RiemannResearch.Analysis.PositiveOccupation
