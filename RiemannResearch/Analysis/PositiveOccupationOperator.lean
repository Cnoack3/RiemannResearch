import RiemannResearch.Analysis.SquareSummableSynthesis
import RiemannResearch.Analysis.HilbertNuclearPositiveSeries
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Bounded occupations of an arbitrary orthonormal family

Source: the standard Hilbert-space analysis/synthesis construction, applied
to the user's all-mode Pareto Mellin regularization, 9 December 2026.
Only `0 ≤ θ j ≤ 1` is required for the global operator. In particular the
harmonic occupations are allowed even though their global sum diverges.
Square summability is imposed only on the restricted columns when proving
a local positive nuclear representation and its exact norm.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.PositiveOccupation

open SquareSummableSynthesis

variable {H G : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def column (v : ℕ → H) (θ : ℕ → ℝ) (j : ℕ) : H :=
  (Real.sqrt (θ j) : ℂ) • v j

omit [CompleteSpace H] in
theorem column_norm_sq (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (j : ℕ) :
    ‖column v θ j‖ ^ 2 = θ j := by
  rw [column, norm_smul, hv.norm_eq_one j, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hθ0 j)]

theorem column_inner_norm_sq (v : ℕ → H) (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (f : H) (j : ℕ) :
    ‖inner ℂ (column v θ j) f‖ ^ 2 = θ j * ‖inner ℂ (v j) f‖ ^ 2 := by
  rw [column, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hθ0 j)]

theorem column_inner_sq_summable (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    Summable (fun j => ‖inner ℂ (column v θ j) f‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun j => sq_nonneg _) (fun j => ?_)
    (Orthonormal.inner_products_summable f hv)
  rw [column_inner_norm_sq v θ hθ0]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hθ1 j) (sq_nonneg (‖inner ℂ (v j) f‖))

def analysisVec (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (f : H) : Coeff ℕ :=
  ⟨fun j => inner ℂ (column v θ j) f,
    (memℓp_gen_iff (by norm_num)).2 (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        column_inner_sq_summable v hv θ hθ0 hθ1 f)⟩

theorem analysisVec_norm_le (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    ‖analysisVec v hv θ hθ0 hθ1 f‖ ≤ ‖f‖ := by
  apply lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  change (∑' j, ‖inner ℂ (column v θ j) f‖ ^ 2) ≤ ‖f‖ ^ 2
  calc
    _ ≤ ∑' j, ‖inner ℂ (v j) f‖ ^ 2 := by
      apply Summable.tsum_le_tsum _
        (column_inner_sq_summable v hv θ hθ0 hθ1 f)
        (Orthonormal.inner_products_summable f hv)
      intro j
      rw [column_inner_norm_sq v θ hθ0]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hθ1 j) (sq_nonneg (‖inner ℂ (v j) f‖))
    _ ≤ _ := Orthonormal.tsum_inner_products_le f hv

def analysis (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    H →L[ℂ] Coeff ℕ :=
  ({ toFun := analysisVec v hv θ hθ0 hθ1
     map_add' := by intro f g; ext j; exact inner_add_right _ _ _
     map_smul' := by intro z f; ext j; exact inner_smul_right _ _ _ } :
    H →ₗ[ℂ] Coeff ℕ).mkContinuous 1 (by
      intro f
      change ‖analysisVec v hv θ hθ0 hθ1 f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using analysisVec_norm_le v hv θ hθ0 hθ1 f)

@[simp] theorem analysis_apply (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) (j : ℕ) :
    analysis v hv θ hθ0 hθ1 f j = inner ℂ (column v θ j) f := rfl

theorem analysis_norm_le_one (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    ‖analysis v hv θ hθ0 hθ1‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

def synthesis (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    Coeff ℕ →L[ℂ] H := (analysis v hv θ hθ0 hθ1).adjoint

theorem synthesis_norm_le_one (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    ‖synthesis v hv θ hθ0 hθ1‖ ≤ 1 := by
  rw [synthesis, ContinuousLinearMap.adjoint.norm_map]
  exact analysis_norm_le_one v hv θ hθ0 hθ1

theorem synthesis_single (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (j : ℕ) :
    synthesis v hv θ hθ0 hθ1 (lp.single 2 j 1) = column v θ j := by
  apply ext_inner_right ℂ
  intro f
  rw [synthesis, ContinuousLinearMap.adjoint_inner_left]
  simp [lp.inner_single_left, analysis_apply]

theorem synthesis_single_smul (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (j : ℕ) (z : ℂ) :
    synthesis v hv θ hθ0 hθ1 (lp.single 2 j z) = z • column v θ j := by
  have he : lp.single 2 j z = z • (lp.single 2 j (1 : ℂ) : Coeff ℕ) := by
    simpa only [smul_eq_mul, mul_one] using
      lp.single_smul (E := fun _ : ℕ => ℂ) 2 j z (1 : ℂ)
  rw [he, map_smul, synthesis_single]

theorem synthesis_hasSum (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (c : Coeff ℕ) :
    HasSum (fun j => c j • column v θ j) (synthesis v hv θ hθ0 hθ1 c) := by
  simpa only [synthesis_single_smul] using
    (synthesis v hv θ hθ0 hθ1).hasSum (lp.hasSum_single (by norm_num) c)

/-- `Bθ* Bθ` is defined without assuming a summable global occupation trace. -/
def operator (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) : H →L[ℂ] H :=
  (synthesis v hv θ hθ0 hθ1).comp (analysis v hv θ hθ0 hθ1)

theorem operator_quadratic (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    (inner ℂ f (operator v hv θ hθ0 hθ1 f)).re =
      ‖analysis v hv θ hθ0 hθ1 f‖ ^ 2 := by
  change (inner ℂ f ((analysis v hv θ hθ0 hθ1).adjoint
    (analysis v hv θ hθ0 hθ1 f))).re = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem operator_quadratic_nonneg (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    0 ≤ (inner ℂ f (operator v hv θ hθ0 hθ1 f)).re := by
  rw [operator_quadratic]
  exact sq_nonneg _

theorem operator_positive (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    (operator v hv θ hθ0 hθ1).IsPositive :=
  (analysis v hv θ hθ0 hθ1).isPositive_adjoint_comp_self

theorem operator_expansion (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    HasSum (fun j => inner ℂ (column v θ j) f • column v θ j)
      (operator v hv θ hθ0 hθ1 f) :=
  synthesis_hasSum v hv θ hθ0 hθ1 (analysis v hv θ hθ0 hθ1 f)

theorem operator_apply_norm_le (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    ‖operator v hv θ hθ0 hθ1 f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ‖synthesis v hv θ hθ0 hθ1‖ * ‖analysis v hv θ hθ0 hθ1 f‖ :=
      (synthesis v hv θ hθ0 hθ1).le_opNorm _
    _ ≤ 1 * ‖analysis v hv θ hθ0 hθ1 f‖ :=
      mul_le_mul_of_nonneg_right (synthesis_norm_le_one v hv θ hθ0 hθ1) (norm_nonneg _)
    _ = ‖analysis v hv θ hθ0 hθ1 f‖ := one_mul _
    _ ≤ ‖f‖ := analysisVec_norm_le v hv θ hθ0 hθ1 f

theorem operator_norm_le_one (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    ‖operator v hv θ hθ0 hθ1‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using operator_apply_norm_le v hv θ hθ0 hθ1 f

theorem operator_adjoint (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    (operator v hv θ hθ0 hθ1).adjoint = operator v hv θ hθ0 hθ1 := by
  simp only [operator, synthesis, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem analysis_mode (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (j : ℕ) :
    analysis v hv θ hθ0 hθ1 (v j) =
      (lp.single 2 j (Real.sqrt (θ j) : ℂ) : Coeff ℕ) := by
  apply lp.ext
  funext k
  change inner ℂ (column v θ k) (v j) = _
  rw [column, inner_smul_left, orthonormal_iff_ite.mp hv k j]
  by_cases hkj : k = j
  · subst k
    simp [lp.single_apply]
  · simp [hkj, lp.single_apply]

theorem operator_eigenvector (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (j : ℕ) :
    operator v hv θ hθ0 hθ1 (v j) = (θ j : ℂ) • v j := by
  rw [operator, ContinuousLinearMap.comp_apply, analysis_mode, synthesis_single_smul,
    column, smul_smul, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hθ0 j)]

/-- The labeled orthonormal modes recover every occupation from the operator.
Thus exact recovery of a common native field from positive occupations does not
identify the occupation schedule, or the resulting operator. -/
theorem operator_eq_iff_occupations_eq (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ η : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (hη0 : ∀ j, 0 ≤ η j) (hη1 : ∀ j, η j ≤ 1) :
    operator v hv θ hθ0 hθ1 = operator v hv η hη0 hη1 ↔ θ = η := by
  constructor
  · intro h
    funext j
    have hj := congrArg (fun A : H →L[ℂ] H => inner ℂ (v j) (A (v j))) h
    rw [operator_eigenvector, operator_eigenvector,
      inner_smul_right, inner_smul_right] at hj
    have hinner : inner ℂ (v j) (v j) = 1 := by
      simpa using (orthonormal_iff_ite.mp hv j j)
    rw [hinner, mul_one, mul_one] at hj
    exact congrArg Complex.re hj
  · intro h
    subst η
    rfl

theorem operator_ne_of_occupations_ne (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ η : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (hη0 : ∀ j, 0 ≤ η j) (hη1 : ∀ j, η j ≤ 1) (hne : θ ≠ η) :
    operator v hv θ hθ0 hθ1 ≠ operator v hv η hη0 hη1 :=
  mt (operator_eq_iff_occupations_eq v hv θ η hθ0 hθ1 hη0 hη1).mp hne

theorem operator_eq_zero_iff_analysis (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    operator v hv θ hθ0 hθ1 f = 0 ↔ analysis v hv θ hθ0 hθ1 f = 0 := by
  constructor
  · intro hz
    have h := operator_quadratic v hv θ hθ0 hθ1 f
    rw [hz, inner_zero_right] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  · intro hz
    simp only [operator, ContinuousLinearMap.comp_apply, hz, map_zero]

theorem operator_eq_zero_iff_modes (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθpos : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    operator v hv θ (fun j => (hθpos j).le) hθ1 f = 0 ↔
      ∀ j, inner ℂ (v j) f = 0 := by
  rw [operator_eq_zero_iff_analysis]
  constructor
  · intro hz j
    have hj := congrArg (fun c : Coeff ℕ => c j) hz
    change inner ℂ (column v θ j) f = 0 at hj
    have hnon : (Real.sqrt (θ j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (hθpos j)))
    simp only [column, inner_smul_left, Complex.conj_ofReal] at hj
    exact (mul_eq_zero.mp hj).resolve_left hnon
  · intro hz
    apply lp.ext
    funext j
    change inner ℂ (column v θ j) f = 0
    rw [column, inner_smul_left, hz j, mul_zero]

theorem operator_mem_closedSpan (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (f : H) :
    operator v hv θ hθ0 hθ1 f ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
  let K := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hc : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  apply hc.mem_of_tendsto (operator_expansion v hv θ hθ0 hθ1 f).tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro N
  apply K.sum_mem
  intro j hj
  apply K.smul_mem
  apply K.smul_mem
  exact (Submodule.span ℂ (Set.range v)).le_topologicalClosure
    (Submodule.subset_span ⟨j, rfl⟩)

theorem mode_mem_operator_range (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθpos : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ 1) (j : ℕ) :
    v j ∈ LinearMap.range
      (operator v hv θ (fun k => (hθpos k).le) hθ1).toLinearMap := by
  refine ⟨((θ j : ℂ)⁻¹) • v j, ?_⟩
  change operator v hv θ (fun k => (hθpos k).le) hθ1 ((θ j : ℂ)⁻¹ • v j) = _
  rw [map_smul, operator_eigenvector, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hθpos j))), one_smul]

/-- Positive occupations preserve the exact support subspace, although the
operator range need not be closed and an inverse may be unbounded. -/
theorem operator_range_closure (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθpos : ∀ j, 0 < θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    (LinearMap.range (operator v hv θ (fun j => (hθpos j).le) hθ1).toLinearMap).topologicalClosure =
      (Submodule.span ℂ (Set.range v)).topologicalClosure := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · rintro f ⟨g, rfl⟩
      exact operator_mem_closedSpan v hv θ (fun j => (hθpos j).le) hθ1 g
    · exact Submodule.isClosed_topologicalClosure _
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro f ⟨j, rfl⟩
    exact mode_mem_operator_range v hv θ hθpos hθ1 j

/-- A global positive nuclear series is a corollary only when the occupation
sum is finite. The global bounded operator itself does not require it. -/
theorem operator_hasSum (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (hs : Summable θ) :
    HasSum (fun j => rankOne (column v θ j) (column v θ j))
      (operator v hv θ hθ0 hθ1) := by
  have hc : Summable (fun j => ‖column v θ j‖ ^ 2) := by
    simpa only [column_norm_sq v hv θ hθ0] using hs
  have hn : Summable (fun j => rankOne (column v θ j) (column v θ j)) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => (rankOne_norm_le _ _).trans_eq (pow_two _).symm) hc
  have he : (∑' j, rankOne (column v θ j) (column v θ j)) =
      operator v hv θ hθ0 hθ1 := by
    apply ContinuousLinearMap.ext
    intro f
    exact ((ContinuousLinearMap.apply ℂ H f).hasSum hn.hasSum).unique
      (operator_expansion v hv θ hθ0 hθ1 f)
  exact he ▸ hn.hasSum

theorem operator_traceNorm (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (hs : Summable θ) :
    HilbertNuclear.traceNorm (operator v hv θ hθ0 hθ1) = ENNReal.ofReal (∑' j, θ j) := by
  have hc : Summable (fun j => ‖column v θ j‖ ^ 2) := by
    simpa only [column_norm_sq v hv θ hθ0] using hs
  simpa only [column_norm_sq v hv θ hθ0] using
    HilbertNuclear.traceNorm_eq_tsum_sq_of_hasSum (column v θ) hc
      (operator_hasSum v hv θ hθ0 hθ1 hs)

def compression (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (R : H →L[ℂ] G) : G →L[ℂ] G :=
  R.comp ((operator v hv θ hθ0 hθ1).comp R.adjoint)

def head (v : ℕ → H) (θ : ℕ → ℝ) (R : H →L[ℂ] G) (N : ℕ) : G →L[ℂ] G :=
  ∑ j ∈ Finset.range N, rankOne (R (column v θ j)) (R (column v θ j))

omit [CompleteSpace G] in
theorem compressed_columns_summable (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hs : Summable θ) (R : H →L[ℂ] G) :
    Summable (fun j => ‖R (column v θ j)‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
    (hs.mul_left (‖R‖ ^ 2))
  calc
    _ ≤ (‖R‖ * ‖column v θ j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2
    _ = ‖R‖ ^ 2 * θ j := by rw [mul_pow, column_norm_sq v hv θ hθ0]

/-- The actual spatial compression has the expected positive rank-one
representation whenever its restricted weighted columns are square summable. -/
theorem compression_hasSum (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (R : H →L[ℂ] G) (hc : Summable (fun j => ‖R (column v θ j)‖ ^ 2)) :
    HasSum (fun j => rankOne (R (column v θ j)) (R (column v θ j)))
      (compression v hv θ hθ0 hθ1 R) := by
  let c : lp (fun _ : ℕ => G) 2 :=
    ⟨fun j => R (column v θ j), (memℓp_gen_iff (by norm_num)).2
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hc)⟩
  have hs := rankOne_summable c c
  have he : (∑' j, rankOne (c j) (c j)) =
      compression v hv θ hθ0 hθ1 R := by
    apply ContinuousLinearMap.ext
    intro f
    have hfirst := (ContinuousLinearMap.apply ℂ G f).hasSum hs.hasSum
    have hsecond := R.hasSum (synthesis_hasSum v hv θ hθ0 hθ1
      (analysis v hv θ hθ0 hθ1 (R.adjoint f)))
    have hterm (j : ℕ) :
        R ((analysis v hv θ hθ0 hθ1 (R.adjoint f) j) • column v θ j) =
          rankOne (c j) (c j) f := by
      rw [map_smul, analysis_apply, ContinuousLinearMap.adjoint_inner_right]
      rfl
    simp only [hterm] at hsecond
    exact hfirst.unique hsecond
  rw [← he]
  exact hs.hasSum

theorem compression_traceNorm (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (R : H →L[ℂ] G) (hc : Summable (fun j => ‖R (column v θ j)‖ ^ 2)) :
    HilbertNuclear.traceNorm (compression v hv θ hθ0 hθ1 R) =
      ENNReal.ofReal (∑' j, ‖R (column v θ j)‖ ^ 2) :=
  HilbertNuclear.traceNorm_eq_tsum_sq_of_hasSum (fun j => R (column v θ j)) hc
    (compression_hasSum v hv θ hθ0 hθ1 R hc)

theorem compression_tail_hasSum (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (R : H →L[ℂ] G) (hc : Summable (fun j => ‖R (column v θ j)‖ ^ 2)) (N : ℕ) :
    HasSum (fun j => rankOne (R (column v θ (j + N))) (R (column v θ (j + N))))
      (compression v hv θ hθ0 hθ1 R - head v θ R N) := by
  exact (hasSum_nat_add_iff' N).mpr (compression_hasSum v hv θ hθ0 hθ1 R hc)

theorem compression_tail_traceNorm (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (R : H →L[ℂ] G) (hc : Summable (fun j => ‖R (column v θ j)‖ ^ 2)) (N : ℕ) :
    HilbertNuclear.traceNorm
      (compression v hv θ hθ0 hθ1 R - head v θ R N) =
      ENNReal.ofReal (∑' j, ‖R (column v θ (j + N))‖ ^ 2) :=
  HilbertNuclear.traceNorm_eq_tsum_sq_of_hasSum
    (fun j => R (column v θ (j + N))) ((summable_nat_add_iff N).mpr hc)
    (compression_tail_hasSum v hv θ hθ0 hθ1 R hc N)

end RiemannResearch.Analysis.PositiveOccupation
