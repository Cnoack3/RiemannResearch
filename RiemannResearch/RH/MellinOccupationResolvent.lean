import RiemannResearch.Analysis.PositiveOccupationResolvent
import RiemannResearch.RH.MellinOccupationCompression

/-!
# The resolvent filter of the actual Mellin occupation operator

Source: the bounded diagonal resolvent identity, specialized to the actual
conductor-ordered Mellin modes in angular-frequency L².

For every occupation sequence in `[0,1]` and every positive `ε`, this module
constructs a two-sided inverse of `Aθ + ε I` and proves the exact quadratic
filter series. Neither global trace finiteness nor completeness of the
legal mode span is assumed. Arithmetic identification of a distinguished
vector's coefficients, capacity saturation, and an RH conclusion require
their separate hypotheses.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.MellinOccupations

open RiemannResearch.Analysis

def capacityFilter (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) : Space →L[ℂ] Space :=
  PositiveOccupation.capacityFilter vector vector_orthonormal θ hθ0 ε hε

def regularizedInverse (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) : Space →L[ℂ] Space :=
  PositiveOccupation.regularizedInverse vector vector_orthonormal θ hθ0 ε hε

theorem capacityFilter_positive (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) : (capacityFilter θ hθ0 ε hε).IsPositive :=
  PositiveOccupation.capacityFilter_positive vector vector_orthonormal θ hθ0 ε hε

theorem capacityFilter_norm_le_one (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) : ‖capacityFilter θ hθ0 ε hε‖ ≤ 1 :=
  PositiveOccupation.capacityFilter_norm_le_one vector vector_orthonormal θ hθ0 ε hε

/-- The explicit Mellin resolvent is an inverse on the whole ambient L² space. -/
theorem shiftedOperator_comp_regularizedInverse (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    (operator θ hθ0 hθ1 + (ε : ℂ) • ContinuousLinearMap.id ℂ Space).comp
      (regularizedInverse θ hθ0 ε hε) = ContinuousLinearMap.id ℂ Space :=
  PositiveOccupation.shiftedOperator_comp_regularizedInverse
    vector vector_orthonormal θ hθ0 hθ1 ε hε

theorem regularizedInverse_comp_shiftedOperator (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    (regularizedInverse θ hθ0 ε hε).comp
      (operator θ hθ0 hθ1 + (ε : ℂ) • ContinuousLinearMap.id ℂ Space) =
      ContinuousLinearMap.id ℂ Space :=
  PositiveOccupation.regularizedInverse_comp_shiftedOperator
    vector vector_orthonormal θ hθ0 hθ1 ε hε

theorem operator_comp_regularizedInverse (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    (operator θ hθ0 hθ1).comp (regularizedInverse θ hθ0 ε hε) =
      capacityFilter θ hθ0 ε hε :=
  PositiveOccupation.operator_comp_regularizedInverse
    vector vector_orthonormal θ hθ0 hθ1 ε hε

theorem capacityFilter_series_summable (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) (f : Space) :
    Summable (fun j => (θ j / (θ j + ε)) * ‖inner ℂ (vector j) f‖ ^ 2) :=
  PositiveOccupation.capacityFilter_series_summable
    vector vector_orthonormal θ hθ0 ε hε f

theorem capacityFilter_quadratic (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) (f : Space) :
    (inner ℂ f (capacityFilter θ hθ0 ε hε f)).re =
      ∑' j, (θ j / (θ j + ε)) * ‖inner ℂ (vector j) f‖ ^ 2 :=
  PositiveOccupation.capacityFilter_quadratic
    vector vector_orthonormal θ hθ0 ε hε f

theorem resolvent_capacity (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (ε : ℝ) (hε : 0 < ε) (f : Space) :
    (inner ℂ f (((operator θ hθ0 hθ1).comp
      (regularizedInverse θ hθ0 ε hε)) f)).re =
      ∑' j, (θ j / (θ j + ε)) * ‖inner ℂ (vector j) f‖ ^ 2 :=
  PositiveOccupation.resolvent_capacity
    vector vector_orthonormal θ hθ0 hθ1 ε hε f

theorem regularizedInverse_of_orthogonal (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (ε : ℝ) (hε : 0 < ε) (f : Space)
    (hf : ∀ j, inner ℂ (vector j) f = 0) :
    regularizedInverse θ hθ0 ε hε f = ((ε : ℂ)⁻¹) • f :=
  PositiveOccupation.regularizedInverse_of_orthogonal
    vector vector_orthonormal θ hθ0 ε hε f hf

end RiemannResearch.RH.Pareto.MellinOccupations
