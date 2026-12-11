import RiemannResearch.Analysis.CompactSpectralWindow
import RiemannResearch.Analysis.PrimeOrbitResponse
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

/-! # Isolated Haar levels and the reduced resolvent -/
noncomputable section
open Filter MeasureTheory Zeta23 Module.End
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open CompactWindow


abbrev level (h : HilbertSpace) (d : ℝ) :=
  eigenspace (haarOp h).toLinearMap (d : ℂ)

def Isolated (h : HilbertSpace) (d M : ℝ) : Prop :=
  0 < M ∧ ∀ j, ‖((d : ℂ) - (mass h j : ℂ))⁻¹‖ ≤ M

theorem isolated_of_pos (h : HilbertSpace) {d : ℝ} (hd : 0 < d) :
    ∃ M, Isolated h d M := by
  have ht : Tendsto (mass h) cofinite (𝓝 0) :=
    (SampledGauge.summable_norm_sq h).tendsto_cofinite_zero
  have ht' := (tendsto_const_nhds (x := (d : ℂ))).sub
    ((Complex.continuous_ofReal.tendsto 0).comp ht)
  have ht'' := (ht'.inv₀ (by simpa using hd.ne')).norm
  let f := fun j => ‖((d : ℂ) - (mass h j : ℂ))⁻¹‖
  let b := ‖((d : ℂ) - ((0 : ℝ) : ℂ))⁻¹‖ + 1
  have hb : 0 < b := by unfold b; positivity
  have he : ∀ᶠ j in cofinite, f j < b := ht''.eventually (gt_mem_nhds (lt_add_one _))
  have hf : {j | ¬ f j < b}.Finite := he
  obtain ⟨M,hm⟩ := (hf.image f).bddAbove
  refine ⟨max M b, hb.trans_le (le_max_right _ _),fun j => ?_⟩
  by_cases hj : f j < b
  · exact hj.le.trans (le_max_right _ _)
  exact (hm ⟨j,hj,rfl⟩).trans (le_max_left _ _)

variable {h : HilbertSpace} {d M : ℝ}

theorem level_zero {x : HilbertSpace} (hx : x ∈ level h d) {j : Index}
    (hj : d ≠ mass h j) : x j = 0 := by
  have h1 : haarOp h x = (d : ℂ) • x := mem_eigenspace_iff.mp hx
  have h2 := haar_apply h x j
  rw [h1] at h2
  change (d : ℂ) * x j = (mass h j : ℂ) * x j at h2
  exact (mul_eq_mul_right_iff.mp h2).resolve_left (by exact_mod_cast hj)

theorem unit_mem {j : Index} (hj : d = mass h j) : unitVec j ∈ level h d :=
  by rw [hj]; exact mem_eigenspace_iff.mpr (haar_unit h j)

theorem level_project (x : HilbertSpace) (j : Index) :
    (level h d).starProjection x j = if d = mass h j then x j else 0 := by
  split_ifs with hj
  · let v : level h d := ⟨unitVec j, unit_mem hj⟩
    have he := (level h d).inner_orthogonalProjectionOnto_eq_of_mem_left v x
    change ⟪unitVec j, (level h d).starProjection x⟫_ℂ = ⟪unitVec j, x⟫_ℂ at he
    simpa only [unitVec_inner] using he
  exact level_zero ((level h d).starProjection_apply_mem x) hj

def reduced (hg : Isolated h d M) : Operator :=
  LinearMap.mkContinuous
    ({ toFun := fun x : HilbertSpace =>
        (⟨fun j => ((d : ℂ) - (mass h j : ℂ))⁻¹ * x j,
          ((lp.memℓp x).const_mul (M : ℂ)).mono' (by
            intro j
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg.1]
            exact mul_le_mul_of_nonneg_right (hg.2 j) (norm_nonneg _))⟩ : HilbertSpace)
       map_add' := by intro x y; ext j; exact mul_add _ _ _
       map_smul' := by intro a x; ext j; exact mul_left_comm _ _ _ } :
       HilbertSpace →ₗ[ℂ] HilbertSpace)
    M (by
      intro x
      have he : M * ‖x‖ = ‖(M : ℂ) • x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg.1]
      rw [he]
      apply lp.norm_mono (by norm_num)
      intro j
      change ‖((d : ℂ) - (mass h j : ℂ))⁻¹ * x j‖ ≤ ‖(M : ℂ) * x j‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg.1]
      exact mul_le_mul_of_nonneg_right (hg.2 j) (norm_nonneg _))

variable (hg : Isolated h d M)

theorem reduced_apply (x : HilbertSpace) (j : Index) :
    reduced hg x j = ((d : ℂ) - (mass h j : ℂ))⁻¹ * x j := rfl

theorem reduced_bound (x : HilbertSpace) : ‖reduced hg x‖ ≤ M * ‖x‖ := by
  have he : M * ‖x‖ = ‖(M : ℂ) • x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg.1]
  rw [he]
  apply lp.norm_mono (by norm_num)
  intro j
  change ‖((d : ℂ) - (mass h j : ℂ))⁻¹ * x j‖ ≤ ‖(M : ℂ) * x j‖
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg.1]
  exact mul_le_mul_of_nonneg_right (hg.2 j) (norm_nonneg _)

theorem reduced_left (x : HilbertSpace) :
    reduced hg ((d : ℂ) • x - haarOp h x) = x - (level h d).starProjection x := by
  ext j
  rw [reduced_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply,
    haar_apply, level_project]
  change _ * ((d : ℂ) * x j - _ * x j) = _
  rw [← sub_mul]
  split_ifs with hj
  · simp [hj]
  rw [inv_mul_cancel_left₀ (sub_ne_zero.mpr (by exact_mod_cast hj)), sub_zero]

theorem reduced_right (x : HilbertSpace) :
    (d : ℂ) • reduced hg x - haarOp h (reduced hg x) = x - (level h d).starProjection x := by
  rw [← reduced_left hg x, map_sub, map_smul]
  congr 1
  ext j
  rw [haar_apply, reduced_apply, reduced_apply, haar_apply]
  ring

theorem reduced_project (x : HilbertSpace) : (level h d).starProjection (reduced hg x) = 0 := by
  ext j
  rw [level_project, reduced_apply]
  split_ifs with hj
  · simp [hj]
  rfl

include hg in
theorem cluster_rank {A : Operator} (hc : IsCompactOperator A) (hs : A.IsSymmetric)
    {r : ℝ} (hr : 0 ≤ r) (hsml : M * (‖A - haarOp h‖ + r) < 1) :
    ∃ f : window A (d : ℂ) r →ₗ[ℂ] level h d, Function.Injective f := by
  apply injection
  intro x hx ho
  have he : reduced hg ((A - haarOp h) x - (A x - (d : ℂ) • x)) = x := by
    rw [sub_apply, sub_sub_sub_cancel_left, reduced_left,
      Submodule.starProjection_apply, (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ho)]
    simp
  by_contra hn
  apply (mul_lt_mul_of_pos_right hsml (norm_pos_iff.mpr hn)).not_ge
  rw [one_mul, mul_assoc, add_mul]
  calc
    ‖x‖ = _ := (congrArg norm he).symm
    _ ≤ _ := reduced_bound hg _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add ((A - haarOp h).le_opNorm _) (upper hc hs hr hx))) hg.1.le


def step (T : ℝ) := (Real.log T)⁻¹

theorem step_pos {T : ℝ} (hT : 1 < T) : 0 < step T := inv_pos.mpr (Real.log_pos hT)

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  Real.tendsto_log_atTop.inv_tendsto_atTop

def perturb (h : HilbertSpace) (t : ℝ) (F : Operator) : Operator :=
  haarOp h + (t : ℂ) • F

theorem perturb_norm (h : HilbertSpace) (F : Operator) {t : ℝ} (ht : 0 < t) :
    ‖perturb h t F - haarOp h‖ = t * ‖F‖ := by
  rw [perturb, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht]

theorem level_finite (h : HilbertSpace) {d : ℝ} (hd : 0 < d) :
    FiniteDimensional ℂ (level h d) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (compact_haar h) (d : ℂ)
    (by exact_mod_cast hd.ne')

theorem actual_perturb (h : HilbertSpace) :
    ∀ᶠ T in atTop, actual h T = perturb h (step T) (logOp h T) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  have hl : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos ht).ne'
  rw [perturb, logOp, smul_smul, step, Complex.ofReal_inv, inv_mul_cancel₀ hl,
    one_smul, add_sub_cancel]

end RiemannResearch.Analysis.PrimeOrbitCovariance
