import RiemannResearch.Analysis.ParetoMultiplicityGram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Multiplicity in the normalized Weil sampling model

Suzuki, arXiv:2610.32704, §2.3 (2.8) motivates the weighted sequence
model. We work in orthonormal coordinates on ℓ² and its tensor square
ℓ²(ι × ι). The convolution of samples is pointwise multiplication before
normalization. No assertion about constructing the Weil space is used.
-/

noncomputable section
open scoped ENNReal InnerProductSpace
open ContinuousLinearMap

namespace RiemannResearch.Analysis.WeilTensor

abbrev H (ι : Type) := lp (fun _ : ι => ℂ) 2
variable {ι : Type} (m : ι → ℕ)

def weight (i : ι) : ℝ := (Real.sqrt (m i))⁻¹

variable (hm : ∀ i, 0 < m i)

include hm in
theorem weight_le (i : ι) : ‖(weight m i : ℂ)‖ ≤ 1 := by
  have hi : (1 : ℝ) ≤ m i := by exact_mod_cast hm i
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold weight; positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hi)

private def dup : ι ↪ ι × ι := ⟨fun i => (i,i), fun _ _ h => (Prod.mk.inj h).1⟩

include hm in
private theorem eval_bound (x : H (ι × ι)) (s : Finset ι) :
    ∑ i ∈ s, ‖(weight m i : ℂ) * x (i,i)‖ ^ (2 : ℝ≥0∞).toReal ≤
      ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
  have h := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    x (s.map dup)
  rw [Finset.sum_map] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i _
  apply Real.rpow_le_rpow (norm_nonneg _) _ ENNReal.toReal_nonneg
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le m hm i)

private def diagonalMap : H (ι × ι) →ₗ[ℂ] H ι where
  toFun x := ⟨fun i => (weight m i : ℂ) * x (i,i), memℓp_gen' (eval_bound m hm x)⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change (weight m i : ℂ) * (x (i,i) + y (i,i)) =
      (weight m i : ℂ) * x (i,i) + (weight m i : ℂ) * y (i,i)
    rw [mul_add]
  map_smul' a x := by
    apply lp.ext
    funext i
    change (weight m i : ℂ) * (a * x (i,i)) = a * ((weight m i : ℂ) * x (i,i))
    ring

private theorem diagonalMap_bound (x : H (ι × ι)) :
    ‖diagonalMap m hm x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (eval_bound m hm x)

def C : H (ι × ι) →L[ℂ] H ι :=
  (diagonalMap m hm).mkContinuous 1 (fun x => by simpa using diagonalMap_bound m hm x)

@[simp] theorem C_apply (x : H (ι × ι)) (i : ι) :
    C m hm x i = (weight m i : ℂ) * x (i,i) := rfl

theorem convolutionTensor_contract : ‖C m hm‖ ≤ 1 :=
  (C m hm).opNorm_le_bound (by norm_num) fun x => by
    rw [one_mul]
    exact diagonalMap_bound m hm x

theorem convolutionTensor_adjoint_basis [DecidableEq ι] (i : ι) (z : ℂ) :
    adjoint (C m hm) (lp.single 2 i z) =
      lp.single 2 (i,i) ((weight m i : ℂ) * z) := by
  apply ext_inner_right ℂ
  intro x
  rw [adjoint_inner_left, lp.inner_single_left, lp.inner_single_left, C_apply]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem adjoint_diag (x : H ι) (i : ι) :
    adjoint (C m hm) x (i,i) = (weight m i : ℂ) * x i := by
  classical
  have he : C m hm (lp.single 2 (i,i) 1) = lp.single 2 i (weight m i : ℂ) := by
    apply lp.ext
    funext j
    rw [C_apply]
    by_cases h : j = i
    · subst j
      simp
    · rw [lp.single_apply_ne _ _ _ (show (j,j) ≠ (i,i) from fun h' => h (Prod.mk.inj h').1),
        lp.single_apply_ne _ _ _ h, mul_zero]
  have h := adjoint_inner_right (C m hm) (lp.single 2 (i,i) 1) x
  rw [he, lp.inner_single_left, lp.inner_single_left] at h
  simpa [RCLike.inner_apply, mul_comm] using h

/-- In raw (weighted) sample coordinates the image of a decomposable tensor
is the pointwise product. -/
def sample (x : H ι) (i : ι) : ℂ := (weight m i : ℂ) * x i

theorem sample_product (x y : H ι) (u : H (ι × ι))
    (hu : ∀ i j, u (i, j) = x i * y j) (i : ι) :
    sample m (C m hm u) i = sample m x i * sample m y i := by
  simp only [sample, C_apply, hu]
  ring

theorem adjoint_off_diagonal (x : H ι) {i j : ι} (hne : i ≠ j) :
    adjoint (C m hm) x (i, j) = 0 := by
  classical
  have he : C m hm (lp.single 2 (i, j) 1) = 0 := by
    apply lp.ext
    funext k
    have hk : (k,k) ≠ (i, j) := fun h => hne
      ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
    rw [C_apply, lp.single_apply_ne _ _ _ hk, mul_zero]
    rfl
  have h := adjoint_inner_right (C m hm) (lp.single 2 (i, j) 1) x
  rw [he, lp.inner_single_left] at h
  simpa [RCLike.inner_apply] using h

def B : H ι →L[ℂ] H ι := (C m hm).comp (adjoint (C m hm))

theorem convolutionTensor_reciprocal (x : H ι) (i : ι) :
    B m hm x i = (m i : ℂ)⁻¹ * x i := by
  rw [B, comp_apply, C_apply, adjoint_diag, ← mul_assoc, ← sq,
    ← Complex.ofReal_pow, weight, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

theorem simple_iff_convolution_coisometry :
    (∀ i, m i = 1) ↔ B m hm = ContinuousLinearMap.id ℂ (H ι) := by
  classical
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    simp [convolutionTensor_reciprocal, h]
  · intro h i
    have e := convolutionTensor_reciprocal m hm (lp.single 2 i 1) i
    rw [h] at e
    simpa using e.symm

theorem multiple_obstruction (i : ι) (hi : 2 ≤ m i) :
    (1 : ℝ) / 2 ≤ ‖ContinuousLinearMap.id ℂ (H ι) - B m hm‖ := by
  classical
  let D := ContinuousLinearMap.id ℂ (H ι) - B m hm
  have hl := (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (D (lp.single 2 i 1)) i).trans (D.le_opNorm (lp.single 2 i 1))
  have hv : D (lp.single 2 i 1) i = ((1 - (m i : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp [D, convolutionTensor_reciprocal]
  rw [hv, Complex.norm_real, Real.norm_eq_abs,
    lp.norm_single (by norm_num), norm_one, mul_one] at hl
  have hk : (2 : ℝ) ≤ m i := by exact_mod_cast hi
  have hl' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk
  rw [one_div (m i : ℝ)] at hl'
  exact le_trans (by linarith : (1 : ℝ) / 2 ≤ 1 - (m i : ℝ)⁻¹)
    ((le_abs_self _).trans hl)

theorem simple_iff_convolution_gap :
    (∀ i, m i = 1) ↔ ‖ContinuousLinearMap.id ℂ (H ι) - B m hm‖ < 1 / 2 := by
  constructor
  · intro h
    rw [(simple_iff_convolution_coisometry m hm).mp h, sub_self, norm_zero]
    norm_num
  · intro h i
    have hpos := hm i
    by_contra hn
    exact h.not_ge (multiple_obstruction m hm i (by omega))

/-- No uniform lower-bound hypothesis is needed. One multiple atom violates
the strict inequality already on a single unit vector. -/
theorem gap_iff_strict_adjoint :
    ‖ContinuousLinearMap.id ℂ (H ι) - B m hm‖ < 1 / 2 ↔
      ∀ x : H ι, x ≠ 0 → ‖x‖ ^ 2 / 2 < ‖adjoint (C m hm) x‖ ^ 2 := by
  classical
  rw [← simple_iff_convolution_gap]
  constructor
  · intro h x hx
    have he : C m hm (adjoint (C m hm) x) = x :=
      DFunLike.congr_fun ((simple_iff_convolution_coisometry m hm).mp h) x
    have ha := adjoint_inner_left (C m hm) (adjoint (C m hm) x) x
    rw [he, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at ha
    have hn : ‖adjoint (C m hm) x‖ ^ 2 = ‖x‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, Complex.ofReal_pow]
      exact ha
    rw [hn]
    exact half_lt_self (pow_pos (norm_pos_iff.mpr hx) _)
  · intro h i
    have hi := hm i
    by_contra hn
    have hu : ‖(lp.single 2 i 1 : H ι)‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    have hne : (lp.single 2 i 1 : H ι) ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
    have ha := h _ hne
    rw [hu, convolutionTensor_adjoint_basis, lp.norm_single (by norm_num), mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, weight, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), one_pow] at ha
    have hk : (2 : ℝ) ≤ m i := by exact_mod_cast (show 2 ≤ m i by omega)
    exact ha.not_ge (by simpa only [one_div] using
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk)

open SelbergSharp Zeta23 ActualZeroOrdinate ParetoMultiplicity
open RiemannResearch.RH.Pareto.GramTransport

/-- All actual nontrivial zeros, both signs. The right side uses the Lean
derivative formulation of simplicity. -/
theorem zeta_gap_iff (rh : RiemannHypothesis) :
    ‖ContinuousLinearMap.id ℂ (H ZeroPoint) - B mult (mult_pos rh)‖ < 1 / 2 ↔ Simple := by
  rw [← simple_iff_convolution_gap]
  exact ⟨fun h z hz => (mult_one_iff rh ⟨z,hz⟩).mp (h ⟨z,hz⟩),
    fun h z => (mult_one_iff rh z).mpr (h z.val z.property)⟩

theorem gap_iff_pareto (rh : RiemannHypothesis) :
    ‖ContinuousLinearMap.id ℂ (H ZeroPoint) - B mult (mult_pos rh)‖ < 1 / 2 ↔
      ∀ T : ℝ, lost T = 0 := by
  rw [zeta_gap_iff rh, simple_iff_lost rh]

end RiemannResearch.Analysis.WeilTensor
