import RiemannResearch.RH.ParetoLegalCriticalPalmDiagonal
import RiemannResearch.RH.ParetoLCMModeTrace
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import Mathlib.Topology.Instances.Matrix

/-! # From legal diagonal saturation to all finite Palm correlations

Source: running-LCM argument in RUNNING_LCM_PALM_LIMIT.md. The exact
orthogonal remainder avoids assuming convergence for linear combinations
of evaluation vectors. The scalar saturation input remains explicit.
-/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)
open SparseComposite QFullDivisorProjection

theorem nested_gram_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W P : Submodule ℂ E) [W.HasOrthogonalProjection] [P.HasOrthogonalProjection]
    (hle : W ≤ P) (x y : E) :
    ⟪P.starProjection x, P.starProjection y⟫_ℂ -
      ⟪W.starProjection x, W.starProjection y⟫_ℂ =
    ⟪P.starProjection x - W.starProjection x, P.starProjection y - W.starProjection y⟫_ℂ := by
  have hp (z : E) : W.starProjection (P.starProjection z) = W.starProjection z :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) z
  have hw (z : E) : W.starProjection (W.starProjection z) = W.starProjection z :=
    Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem z)
  have hxy : ⟪P.starProjection x, W.starProjection y⟫_ℂ =
      ⟪W.starProjection x, W.starProjection y⟫_ℂ := by
    rw [← W.inner_starProjection_left_eq_right, hp,
      W.inner_starProjection_left_eq_right, W.inner_starProjection_left_eq_right, hw]
  have hyx : ⟪W.starProjection x, P.starProjection y⟫_ℂ =
      ⟪W.starProjection x, W.starProjection y⟫_ℂ := by
    rw [W.inner_starProjection_left_eq_right, hp, W.inner_starProjection_left_eq_right, hw]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hxy, hyx, sub_self, sub_zero]

/-- A diagonal defect controls the full complex kernel, including its phase. -/
theorem kernel_limit_of_gram_error {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] (v : ∀ j, ℝ → E j)
    {A B : ℕ → ℝ → ℝ → ℂ} {K : ℝ → ℝ → ℂ}
    (err : ∀ j x y, B j x y - A j x y = ⟪v j x, v j y⟫_ℂ)
    (hb : ∀ x y, Tendsto (fun j => B j x y) atTop (𝓝 (K x y)))
    (ha : ∀ x, Tendsto (fun j => (A j x x).re) atTop (𝓝 (K x x).re))
    (x y : ℝ) : Tendsto (fun j => A j x y) atTop (𝓝 (K x y)) := by
  have hv (z : ℝ) : Tendsto (fun j => ‖v j z‖) atTop (𝓝 0) := by
    have h := ((Complex.continuous_re.tendsto _).comp (hb z z)).sub (ha z)
    have he (j : ℕ) : (B j z z).re - (A j z z).re = ‖v j z‖ ^ 2 := by
      rw [← Complex.sub_re, err]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v j z)).symm
    simp only [Function.comp_apply, sub_self, he] at h
    simpa using h.sqrt
  have hzero : Tendsto (fun j => ⟪v j x, v j y⟫_ℂ) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => norm_inner_le_norm _ _)
      (by simpa using (hv x).mul (hv y))
  have h := (hb x y).sub hzero
  simpa only [← err, sub_sub_cancel, sub_zero] using h

/-- Exact missing Gram at a critical zero. -/
def legalRemainder (N : ℕ) (c x : ℝ) : ClassFiber N :=
  (palmClassSpace N c).starProjection (chartClassVector N c x) -
  (complexLegalClassSpace N).starProjection (chartClassVector N c x)

theorem legalRemainder_gram (N : ℕ) {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0)
    (x y : ℝ) :
    palmAtOrigin (unfoldedResidueKernel N c) x y - legalClassKernel N c x y =
      ⟪legalRemainder N c x, legalRemainder N c y⟫_ℂ := by
  rw [← palmClassSpace_inner]
  exact nested_gram_error _ _ (complexLegalClassSpace_le_palm hz) _ _

def phasedPalm (x y : ℝ) : ℂ :=
  Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) *
    (Complex.exp (((Real.pi * y : ℝ) : ℂ) * Complex.I) * (reducedSineKernel x y : ℂ))

theorem phasedPalm_diag (x : ℝ) : (phasedPalm x x).re = 1 - Real.sinc (Real.pi * x)^2 := by
  simp [phasedPalm, ← mul_assoc, ← Complex.exp_add, neg_mul, reducedSineKernel_diag, pow_two]

theorem lcm_full_iff_diagonal {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0) :
    (∀ x y, Tendsto (fun j => legalClassKernel (compositeIndex j) c x y)
      atTop (𝓝 (phasedPalm x y))) ↔ LCMModeDiagonalLimit c 1 := by
  constructor
  · intro h x
    simpa [Function.comp_def, legalClassKernel_diag_eq_legalQuotientDiagonal,
      phasedPalm_diag, lostModeDensity] using (Complex.continuous_re.tendsto _).comp (h x x)
  · intro h
    refine kernel_limit_of_gram_error (E := fun j => ClassFiber (compositeIndex j))
      (fun j => legalRemainder (compositeIndex j) c)
      (B := fun j => palmAtOrigin (unfoldedResidueKernel (compositeIndex j) c))
      (fun j => legalRemainder_gram _ hz)
      (unfoldedResidueKernel_palm_tendsto _ compositeIndex_tendsto c) ?_
    intro x
    simpa [legalClassKernel_diag_eq_legalQuotientDiagonal, phasedPalm_diag,
      lostModeDensity] using h x

theorem lcm_full_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hz : riemannZeta (criticalPoint c) = 0) (h : LCMModeDiagonalLimit c 1)
    (x : ι → ℝ) :
    Tendsto (fun j => Matrix.det (fun i k =>
      legalClassKernel (compositeIndex j) c (x i) (x k))) atTop
      (𝓝 (Matrix.det (fun i k => (reducedSineKernel (x i) (x k) : ℂ)))) := by
  let G : Matrix ι ι ℂ := fun i k => phasedPalm (x i) (x k)
  have hp : Tendsto (fun j i k => palmAtOrigin
      (unfoldedResidueKernel (compositeIndex j) c) (x i) (x k)) atTop (𝓝 G) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k =>
      unfoldedResidueKernel_palm_tendsto _ compositeIndex_tendsto c (x i) (x k)
  have he := tendsto_nhds_unique ((continuous_id.matrix_det.tendsto G).comp hp)
    (unfoldedResidueKernel_palm_det_tendsto _ compositeIndex_tendsto c x)
  have hl : Tendsto (fun j i k => legalClassKernel (compositeIndex j) c (x i) (x k))
      atTop (𝓝 G) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k =>
      (lcm_full_iff_diagonal hz).2 h (x i) (x k)
  exact he ▸ (continuous_id.matrix_det.tendsto G).comp hl

end RiemannResearch.RH.Pareto.ResidueMellin
