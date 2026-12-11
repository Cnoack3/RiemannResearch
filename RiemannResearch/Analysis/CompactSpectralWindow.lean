import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-! # Residual bounds on compact self-adjoint spectral windows

The algebraic sum is enough. No finite-rank assumption is needed for the bounds.
-/
noncomputable section
open Filter Module.End
open scoped Topology InnerProductSpace ComplexConjugate
namespace RiemannResearch.Analysis.CompactWindow
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

def window (A : H →L[ℂ] H) (c : ℂ) (r : ℝ) : Submodule ℂ H :=
  ⨆ z : ℂ, ⨆ _ : ‖z - c‖ ≤ r, eigenspace A.toLinearMap z

theorem resolution (hc : IsCompactOperator A) (hs : A.IsSymmetric) :
    IsHilbertSum ℂ (fun z : ℂ => eigenspace A.toLinearMap z)
      (fun z => (eigenspace A.toLinearMap z).subtypeₗᵢ) := by
  apply IsHilbertSum.mkInternal (eigenspace A.toLinearMap) hs.orthogonalFamily_eigenspaces
  rw [← Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs]
  simp


variable (U : IsHilbertSum ℂ (fun z : ℂ => eigenspace A.toLinearMap z)
    (fun z => (eigenspace A.toLinearMap z).subtypeₗᵢ))

theorem coord (x : H) (z : ℂ) (v : eigenspace A.toLinearMap z) :
    ⟪v, U.linearIsometryEquiv x z⟫_ℂ = ⟪(v : H), x⟫_ℂ := by
  classical
  refine (lp.inner_single_left (𝕜 := ℂ) (G := fun w => eigenspace A.toLinearMap w)
    z v (U.linearIsometryEquiv x)).symm.trans ?_
  rw [← U.linearIsometryEquiv.symm.inner_map_map,
    U.linearIsometryEquiv.symm_apply_apply,
    U.linearIsometryEquiv_symm_apply_single]
  rfl

theorem residual_coord (hs : A.IsSymmetric) (x : H) (c z : ℂ) :
    U.linearIsometryEquiv (A x - c • x) z =
      (z - c) • U.linearIsometryEquiv x z := by
  apply ext_inner_left ℂ
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have he : A v = z • (v : H) := mem_eigenspace_iff.mp v.property
  have hh := hs.conj_eigenvalue_eq_self
    (hasEigenvalue_of_hasEigenvector (show HasEigenvector A.toLinearMap z (v : H) from
      ⟨v.property, by simpa using hv⟩))
  have hs' : ⟪A v, x⟫_ℂ = ⟪(v : H), A x⟫_ℂ := hs _ _
  rw [coord, inner_smul_right, coord, inner_sub_right, ← hs', he,
    inner_smul_left, hh, inner_smul_right, sub_mul]

omit [CompleteSpace H] in
theorem eig_le {z c : ℂ} {r : ℝ} (hz : ‖z - c‖ ≤ r) :
    eigenspace A.toLinearMap z ≤ window A c r :=
  le_iSup_of_le z (le_iSup_of_le hz le_rfl)

theorem upper (hc : IsCompactOperator A) (hs : A.IsSymmetric) {x : H} {c : ℂ}
    {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ window A c r) :
    ‖A x - c • x‖ ≤ r * ‖x‖ := by
  let U := resolution hc hs
  let D := U.linearIsometryEquiv
  have h : ‖D (A x - c • x)‖ ≤ ‖(r : ℂ) • D x‖ := by
    apply lp.norm_mono (by norm_num)
    intro z
    change ‖U.linearIsometryEquiv _ z‖ ≤ ‖(r : ℂ) • U.linearIsometryEquiv x z‖
    rw [residual_coord U hs, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
    by_cases hz : ‖z - c‖ ≤ r
    · exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    have hz0 : U.linearIsometryEquiv x z = 0 := by
      apply ext_inner_left ℂ
      intro v
      rw [coord, inner_zero_right]
      have ho : window A c r ≤ (eigenspace A.toLinearMap z)ᗮ := by
        refine iSup_le fun w => iSup_le fun hw => ?_
        intro y hy
        rw [Submodule.mem_orthogonal]
        intro u hu
        exact hs.orthogonalFamily_eigenspaces (show z ≠ w by rintro rfl; contradiction)
          ⟨u,hu⟩ ⟨y,hy⟩
      exact (Submodule.mem_orthogonal _ _).mp (ho hx) _ v.property
    simp [hz0]
  simpa only [norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr] using h

theorem lower (hc : IsCompactOperator A) (hs : A.IsSymmetric) {x : H} {c : ℂ}
    {r : ℝ} (hr : 0 ≤ r) (hx : x ∈ (window A c r)ᗮ) :
    r * ‖x‖ ≤ ‖A x - c • x‖ := by
  let U := resolution hc hs
  let D := U.linearIsometryEquiv
  have h : ‖(r : ℂ) • D x‖ ≤ ‖D (A x - c • x)‖ := by
    apply lp.norm_mono (by norm_num)
    intro z
    change ‖(r : ℂ) • U.linearIsometryEquiv x z‖ ≤ ‖U.linearIsometryEquiv _ z‖
    rw [residual_coord U hs, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
    rcases le_total r ‖z - c‖ with hz|hz
    · exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    have hz0 : U.linearIsometryEquiv x z = 0 := by
      apply ext_inner_left ℂ
      intro v
      rw [coord, inner_zero_right]
      exact (Submodule.mem_orthogonal _ _).mp hx _ (eig_le hz v.property)
    simp [hz0]
  simpa only [norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr] using h

theorem exists_near (hc : IsCompactOperator A) (hs : A.IsSymmetric)
    {x : H} {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hx : ‖A x - c • x‖ < r * ‖x‖) :
    ∃ z, HasEigenvalue A.toLinearMap z ∧ ‖z - c‖ ≤ r := by
  by_contra! hn
  have h : window A c r ≤ ⊥ := by
    refine iSup_le fun z => iSup_le fun hz => ?_
    by_contra hh
    exact (hn z (show eigenspace A.toLinearMap z ≠ ⊥ from fun e => hh e.le)).not_ge hz
  exact hx.not_ge (lower hc hs hr (Submodule.orthogonal_le h (by simp)))

omit [CompleteSpace H] in
theorem injection {V W : Submodule ℂ H} [W.HasOrthogonalProjection]
    (h : ∀ x ∈ V, x ∈ Wᗮ → x = 0) :
    ∃ f : V →ₗ[ℂ] W, Function.Injective f := by
  refine ⟨W.orthogonalProjectionOnto.toLinearMap.comp V.subtype, ?_⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply Subtype.ext
  exact h x x.property ((W.orthogonalProjectionOnto_eq_zero_iff).mp hx)

end RiemannResearch.Analysis.CompactWindow
