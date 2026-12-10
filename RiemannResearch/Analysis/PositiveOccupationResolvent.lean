import RiemannResearch.Analysis.PositiveOccupationOperator
import Mathlib.Tactic.Ring

/-!
# The bounded resolvent filter of an occupation operator

Source: the standard diagonal resolvent identity, proved directly from the
actual analysis/synthesis operator in `PositiveOccupationOperator`.

For `ε > 0`, the occupations `η j = θ j / (θ j + ε)` define a positive
contraction `Q`. The operator `R = ε⁻¹ • (I - Q)` is a two-sided inverse
of `Aθ + ε I`, and `Aθ R = Q`. The construction assumes neither global
trace summability nor completeness of the orthonormal family. In particular,
`R` acts by `ε⁻¹` on the orthogonal complement of the legal mode span.

The final quadratic identity supplies an actual operator realization of
regularized capacity. It does not establish arithmetic capacity saturation.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.PositiveOccupation

variable {H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem column_summand (v : ℕ → H) (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (f : H) (j : ℕ) :
    inner ℂ (column v θ j) f • column v θ j =
      ((θ j : ℂ) * inner ℂ (v j) f) • v j := by
  simp only [column, inner_smul_left, Complex.conj_ofReal, smul_smul]
  congr 1
  calc
    ((Real.sqrt (θ j) : ℂ) * inner ℂ (v j) f) * (Real.sqrt (θ j) : ℂ) =
        ((Real.sqrt (θ j) : ℂ) * (Real.sqrt (θ j) : ℂ)) *
          inner ℂ (v j) f := by ring
    _ = _ := by
      rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hθ0 j)]

/-- The actual operator has its diagonal expansion on every ambient vector,
without an assumption that the orthonormal family spans the ambient space. -/
theorem operator_weighted_expansion (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    HasSum (fun j => ((θ j : ℂ) * inner ℂ (v j) f) • v j)
      (operator v hv θ hθ0 hθ1 f) := by
  simpa only [column_summand v θ hθ0 f] using
    operator_expansion v hv θ hθ0 hθ1 f

/-- Occupation operators on the same labeled orthonormal family commute. -/
theorem operator_comp_commute (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (η : ℕ → ℝ) (hη0 : ∀ j, 0 ≤ η j) (hη1 : ∀ j, η j ≤ 1) :
    (operator v hv θ hθ0 hθ1).comp (operator v hv η hη0 hη1) =
      (operator v hv η hη0 hη1).comp (operator v hv θ hθ0 hθ1) := by
  ext f
  change operator v hv θ hθ0 hθ1 (operator v hv η hη0 hη1 f) =
    operator v hv η hη0 hη1 (operator v hv θ hθ0 hθ1 f)
  have hs₁ := (operator v hv θ hθ0 hθ1).hasSum
    (operator_weighted_expansion v hv η hη0 hη1 f)
  have hs₂ := (operator v hv η hη0 hη1).hasSum
    (operator_weighted_expansion v hv θ hθ0 hθ1 f)
  simp only [map_smul, operator_eigenvector, smul_smul] at hs₁ hs₂
  apply hs₁.unique
  convert hs₂ using 1
  funext j
  congr 1
  ring

def regularizedWeight (θ : ℕ → ℝ) (ε : ℝ) (j : ℕ) : ℝ :=
  θ j / (θ j + ε)

theorem regularizedWeight_nonneg (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) (j : ℕ) : 0 ≤ regularizedWeight θ ε j :=
  div_nonneg (hθ0 j) (add_nonneg (hθ0 j) hε.le)

theorem regularizedWeight_le_one (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (ε : ℝ) (hε : 0 < ε) (j : ℕ) : regularizedWeight θ ε j ≤ 1 := by
  apply (div_le_one (add_pos_of_nonneg_of_pos (hθ0 j) hε)).mpr
  exact le_add_of_nonneg_right hε.le

def capacityFilter (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (ε : ℝ) (hε : 0 < ε) : H →L[ℂ] H :=
  operator v hv (regularizedWeight θ ε)
    (regularizedWeight_nonneg θ hθ0 ε hε) (regularizedWeight_le_one θ hθ0 ε hε)

def shiftedOperator (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℝ) : H →L[ℂ] H :=
  operator v hv θ hθ0 hθ1 + (ε : ℂ) • ContinuousLinearMap.id ℂ H

def regularizedInverse (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (ε : ℝ) (hε : 0 < ε) : H →L[ℂ] H :=
  ((ε : ℂ)⁻¹) • (ContinuousLinearMap.id ℂ H - capacityFilter v hv θ hθ0 ε hε)

theorem capacityFilter_positive (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (ε : ℝ) (hε : 0 < ε) :
    (capacityFilter v hv θ hθ0 ε hε).IsPositive :=
  operator_positive v hv (regularizedWeight θ ε)
    (regularizedWeight_nonneg θ hθ0 ε hε) (regularizedWeight_le_one θ hθ0 ε hε)

theorem capacityFilter_norm_le_one (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (ε : ℝ) (hε : 0 < ε) :
    ‖capacityFilter v hv θ hθ0 ε hε‖ ≤ 1 :=
  operator_norm_le_one v hv (regularizedWeight θ ε)
    (regularizedWeight_nonneg θ hθ0 ε hε) (regularizedWeight_le_one θ hθ0 ε hε)

private theorem shiftedOperator_mode (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℝ) (j : ℕ) :
    shiftedOperator v hv θ hθ0 hθ1 ε (v j) = ((θ j + ε : ℝ) : ℂ) • v j := by
  change operator v hv θ hθ0 hθ1 (v j) + (ε : ℂ) • v j = _
  rw [operator_eigenvector, ← add_smul, Complex.ofReal_add]

/-- The shifted operator times the capacity filter is the original operator. -/
theorem shiftedOperator_filter_apply (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (f : H) :
    shiftedOperator v hv θ hθ0 hθ1 ε (capacityFilter v hv θ hθ0 ε hε f) =
      operator v hv θ hθ0 hθ1 f := by
  have hs := (shiftedOperator v hv θ hθ0 hθ1 ε).hasSum
    (operator_weighted_expansion v hv (regularizedWeight θ ε)
      (regularizedWeight_nonneg θ hθ0 ε hε)
      (regularizedWeight_le_one θ hθ0 ε hε) f)
  apply hs.unique
  convert operator_weighted_expansion v hv θ hθ0 hθ1 f using 1
  funext j
  rw [map_smul, shiftedOperator_mode, smul_smul]
  congr 1
  have hcancel : (regularizedWeight θ ε j : ℂ) * ((θ j + ε : ℝ) : ℂ) =
      (θ j : ℂ) := by
    change ((θ j / (θ j + ε) : ℝ) : ℂ) * ((θ j + ε : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, div_mul_cancel₀ (θ j)
      (ne_of_gt (add_pos_of_nonneg_of_pos (hθ0 j) hε))]
  calc
    ((regularizedWeight θ ε j : ℂ) * inner ℂ (v j) f) * ((θ j + ε : ℝ) : ℂ) =
        ((regularizedWeight θ ε j : ℂ) * ((θ j + ε : ℝ) : ℂ)) *
          inner ℂ (v j) f := by ring
    _ = _ := by rw [hcancel]

theorem capacityFilter_shifted_apply (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (f : H) :
    capacityFilter v hv θ hθ0 ε hε (shiftedOperator v hv θ hθ0 hθ1 ε f) =
      operator v hv θ hθ0 hθ1 f := by
  have hc : capacityFilter v hv θ hθ0 ε hε (operator v hv θ hθ0 hθ1 f) =
      operator v hv θ hθ0 hθ1 (capacityFilter v hv θ hθ0 ε hε f) :=
    (congrArg (fun U : H →L[ℂ] H => U f)
      (operator_comp_commute v hv θ hθ0 hθ1 (regularizedWeight θ ε)
        (regularizedWeight_nonneg θ hθ0 ε hε)
        (regularizedWeight_le_one θ hθ0 ε hε))).symm
  change capacityFilter v hv θ hθ0 ε hε
    (operator v hv θ hθ0 hθ1 f + (ε : ℂ) • f) = _
  rw [map_add, map_smul, hc]
  exact shiftedOperator_filter_apply v hv θ hθ0 hθ1 ε hε f

/-- `(Aθ + ε I) R = I` on the whole ambient space, including the mode complement. -/
theorem shiftedOperator_comp_regularizedInverse (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    (shiftedOperator v hv θ hθ0 hθ1 ε).comp (regularizedInverse v hv θ hθ0 ε hε) =
      ContinuousLinearMap.id ℂ H := by
  ext f
  change shiftedOperator v hv θ hθ0 hθ1 ε
    (((ε : ℂ)⁻¹) • (f - capacityFilter v hv θ hθ0 ε hε f)) = f
  rw [map_smul, map_sub, shiftedOperator_filter_apply]
  change ((ε : ℂ)⁻¹) •
    ((operator v hv θ hθ0 hθ1 f + (ε : ℂ) • f) - operator v hv θ hθ0 hθ1 f) = f
  rw [add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), one_smul]

/-- The same explicit operator also satisfies `R (Aθ + ε I) = I`. -/
theorem regularizedInverse_comp_shiftedOperator (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    (regularizedInverse v hv θ hθ0 ε hε).comp (shiftedOperator v hv θ hθ0 hθ1 ε) =
      ContinuousLinearMap.id ℂ H := by
  ext f
  change ((ε : ℂ)⁻¹) •
    (shiftedOperator v hv θ hθ0 hθ1 ε f -
      capacityFilter v hv θ hθ0 ε hε (shiftedOperator v hv θ hθ0 hθ1 ε f)) = f
  rw [capacityFilter_shifted_apply]
  change ((ε : ℂ)⁻¹) •
    ((operator v hv θ hθ0 hθ1 f + (ε : ℂ) • f) - operator v hv θ hθ0 hθ1 f) = f
  rw [add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), one_smul]

/-- The actual regularized operator `Aθ (Aθ + ε I)⁻¹` is the occupation filter. -/
theorem operator_comp_regularizedInverse (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    (operator v hv θ hθ0 hθ1).comp (regularizedInverse v hv θ hθ0 ε hε) =
      capacityFilter v hv θ hθ0 ε hε := by
  ext f
  have hd : operator v hv θ hθ0 hθ1 f -
      operator v hv θ hθ0 hθ1 (capacityFilter v hv θ hθ0 ε hε f) =
      (ε : ℂ) • capacityFilter v hv θ hθ0 ε hε f := by
    rw [← shiftedOperator_filter_apply v hv θ hθ0 hθ1 ε hε f]
    change (operator v hv θ hθ0 hθ1 (capacityFilter v hv θ hθ0 ε hε f) +
      (ε : ℂ) • capacityFilter v hv θ hθ0 ε hε f) -
      operator v hv θ hθ0 hθ1 (capacityFilter v hv θ hθ0 ε hε f) = _
    exact add_sub_cancel_left _ _
  change operator v hv θ hθ0 hθ1
    (((ε : ℂ)⁻¹) • (f - capacityFilter v hv θ hθ0 ε hε f)) = _
  rw [map_smul, map_sub, hd, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), one_smul]

theorem capacityFilter_series_summable (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (ε : ℝ) (hε : 0 < ε) (f : H) :
    Summable (fun j => (θ j / (θ j + ε)) * ‖inner ℂ (v j) f‖ ^ 2) := by
  simpa only [column_inner_norm_sq v (regularizedWeight θ ε)
    (regularizedWeight_nonneg θ hθ0 ε hε), regularizedWeight] using
      column_inner_sq_summable v hv (regularizedWeight θ ε)
        (regularizedWeight_nonneg θ hθ0 ε hε)
        (regularizedWeight_le_one θ hθ0 ε hε) f

theorem capacityFilter_quadratic (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (ε : ℝ) (hε : 0 < ε) (f : H) :
    (inner ℂ f (capacityFilter v hv θ hθ0 ε hε f)).re =
      ∑' j, (θ j / (θ j + ε)) * ‖inner ℂ (v j) f‖ ^ 2 := by
  rw [capacityFilter, operator_quadratic, SquareSummableSynthesis.norm_sq]
  change (∑' j, ‖inner ℂ (column v (regularizedWeight θ ε) j) f‖ ^ 2) = _
  simp only [column_inner_norm_sq v (regularizedWeight θ ε)
    (regularizedWeight_nonneg θ hθ0 ε hε), regularizedWeight]

theorem resolvent_capacity (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (f : H) :
    (inner ℂ f (((operator v hv θ hθ0 hθ1).comp
      (regularizedInverse v hv θ hθ0 ε hε)) f)).re =
      ∑' j, (θ j / (θ j + ε)) * ‖inner ℂ (v j) f‖ ^ 2 := by
  rw [operator_comp_regularizedInverse]
  exact capacityFilter_quadratic v hv θ hθ0 ε hε f

/-- Orthogonal-complement vectors retain the scalar resolvent `ε⁻¹`;
the construction never silently replaces the ambient identity by a projection. -/
theorem regularizedInverse_of_orthogonal (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (ε : ℝ) (hε : 0 < ε)
    (f : H) (hf : ∀ j, inner ℂ (v j) f = 0) :
    regularizedInverse v hv θ hθ0 ε hε f = ((ε : ℂ)⁻¹) • f := by
  have hq : capacityFilter v hv θ hθ0 ε hε f = 0 := by
    apply (operator_eq_zero_iff_analysis v hv (regularizedWeight θ ε)
      (regularizedWeight_nonneg θ hθ0 ε hε)
      (regularizedWeight_le_one θ hθ0 ε hε) f).2
    apply lp.ext
    funext j
    change inner ℂ (column v (regularizedWeight θ ε) j) f = 0
    rw [column, inner_smul_left, hf j, mul_zero]
  change ((ε : ℂ)⁻¹) • (f - capacityFilter v hv θ hθ0 ε hε f) = _
  rw [hq, sub_zero]

end RiemannResearch.Analysis.PositiveOccupation
