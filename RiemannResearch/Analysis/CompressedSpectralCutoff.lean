import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! # Sharp cutoffs of finite-dimensional compressions

Source: the folded Nyman loss argument, sections 6 and 7. We use the eigenbasis
of the compressed projection. For a graph operator K the compression is
R = (I + K* K)⁻¹, so the endpoint r = 1 / 2 belongs to the high K* K sector.
The error bound below works even without assuming positivity of R.
-/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace RiemannResearch.Analysis.CompressedSpectralCutoff

section Finite
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {T : F →ₗ[ℂ] F}

/-- The orthogonal cutoff on the closed lower spectral interval. -/
def lower (h : T.IsSymmetric) (t : ℝ) (v : F) : F :=
  let b := h.eigenvectorBasis rfl
  ∑ i, (if h.eigenvalues rfl i ≤ t then b.repr v i else 0) • b i

theorem lower_coord (h : T.IsSymmetric) (t : ℝ) (v : F)
    (i : Fin (Module.finrank ℂ F)) :
    (h.eigenvectorBasis rfl).repr (lower h t v) i =
      if h.eigenvalues rfl i ≤ t then (h.eigenvectorBasis rfl).repr v i else 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  exact (h.eigenvectorBasis rfl).orthonormal.inner_right_sum
    (fun j => if h.eigenvalues rfl j ≤ t then (h.eigenvectorBasis rfl).repr v j else 0)
    (Finset.mem_univ i)

private theorem scalar_bound {t c : ℝ} (hc : 0 ≤ c) (hl : 1 ≤ c * t)
    (hu : 1 ≤ c * (1 - t)) (r : ℝ) (z : ℂ) :
    ‖(if r ≤ t then z else 0) - (z - ↑r * z)‖ ≤
      c * ‖↑r * z - ↑r * (↑r * z)‖ := by
  rw [show (r : ℂ) * z - ↑r * (↑r * z) = ((1 - r:ℝ):ℂ) * (↑r * z) by push_cast; ring]
  split
  · rename_i hr
    rw [sub_sub_cancel, norm_mul ((↑(1 - r : ℝ)) : ℂ), Complex.norm_real,
      Real.norm_eq_abs, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by
      have : 1 - t ≤ |1 - r| := le_trans (by linarith) (le_abs_self _)
      exact hu.trans (mul_le_mul_of_nonneg_left this hc))
  · rename_i hr
    rw [zero_sub, norm_neg, show z - (r:ℂ)*z = ((1 - r:ℝ):ℂ)*z by push_cast; ring,
      mul_left_comm, norm_mul (r:ℂ), Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (hl.trans (mul_le_mul_of_nonneg_left ((le_of_not_ge hr).trans (le_abs_self _)) hc))

omit [FiniteDimensional ℂ F] in
private theorem parseval (b : OrthonormalBasis (Fin (Module.finrank ℂ F)) ℂ F) (x : F) :
    ∑ i, ‖b.repr x i‖^2 = ‖x‖^2 := by
  simp_rw [OrthonormalBasis.repr_apply_apply]
  exact b.sum_sq_norm_inner_right x

/-- A finite quantitative comparison with the linear complement. -/
theorem lower_error (h : T.IsSymmetric) (v : F) {t c : ℝ}
    (hc : 0 ≤ c) (hl : 1 ≤ c * t) (hu : 1 ≤ c * (1 - t)) :
    ‖lower h t v - (v - T v)‖ ≤ c * ‖T v - T (T v)‖ := by
  let b := h.eigenvectorBasis rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← parseval b, ← parseval b (T v - T (T v)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  dsimp [b]
  simp only [map_sub, PiLp.sub_apply, lower_coord, h.eigenvectorBasis_apply_self_apply]
  exact scalar_bound hc hl hu _ _

end Finite

section Compression
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (M V : Submodule ℂ H) [FiniteDimensional ℂ M] [V.HasOrthogonalProjection]

def compression : M →ₗ[ℂ] M :=
  M.orthogonalProjectionOnto.toLinearMap.comp
    (V.starProjection.toLinearMap.comp M.subtype)

theorem compression_symm : (compression M V).IsSymmetric := by
  intro x y
  change ⟪M.orthogonalProjectionOnto (V.starProjection (x : H)), y⟫_ℂ =
    ⟪x, M.orthogonalProjectionOnto (V.starProjection (y : H))⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_starProjection_left_eq_right]

/-- Embedded cutoff of the cell compression, applied to the cell averages of x. -/
def embedded (t : ℝ) (x : H) : H :=
  (lower (compression_symm M V) t (M.orthogonalProjectionOnto x) : M)

theorem embedded_error (x : H) {t c : ℝ} (hc : 0 ≤ c) (hl : 1 ≤ c * t)
    (hu : 1 ≤ c * (1 - t)) :
    let R := fun y => M.starProjection (V.starProjection (M.starProjection y))
    ‖embedded M V t x - (M.starProjection x - R x)‖ ≤
      c * ‖R x - M.starProjection (V.starProjection (R x))‖ :=
  lower_error (compression_symm M V) (M.orthogonalProjectionOnto x) hc hl hu

theorem project_varying (A : ℕ → Submodule ℂ H) [∀ n, (A n).HasOrthogonalProjection]
    {x y : H} {u : ℕ → H} (hx : Tendsto u atTop (𝓝 x))
    (hy : Tendsto (fun n => (A n).starProjection x) atTop (𝓝 y)) :
    Tendsto (fun n => (A n).starProjection (u n)) atTop (𝓝 y) := by
  have hz : Tendsto (fun n => (A n).starProjection (u n - x)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (A n).norm_starProjection_apply_le _)
        (by simpa using (hx.sub_const x).norm)
  have h := hz.add hy
  simp only [map_sub, sub_add_cancel, zero_add] at h
  exact h

/-- On every vector the closed lower spectral cutoff of the compression converges
to the complementary projection. The cutoff can be anywhere strictly inside (0,1). -/
theorem embedded_tendsto
    (A B : ℕ → Submodule ℂ H) [∀ n, FiniteDimensional ℂ (A n)]
    [∀ n, (B n).HasOrthogonalProjection]
    (W : Submodule ℂ H) [W.HasOrthogonalProjection]
    (ha : ∀ x, Tendsto (fun n => (A n).starProjection x) atTop (𝓝 x))
    (hb : ∀ x, Tendsto (fun n => (B n).starProjection x) atTop (𝓝 (W.starProjection x)))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x : H) :
    Tendsto (fun n => embedded (A n) (B n) t x) atTop (𝓝 (x - W.starProjection x)) := by
  let c := max (1 / t) (1 / (1 - t))
  have hc : 0 ≤ c := le_trans (by positivity : (0:ℝ) ≤ 1 / t) (le_max_left _ _)
  have hl : 1 ≤ c * t := (div_le_iff₀ ht).mp (le_max_left _ _)
  have hu : 1 ≤ c * (1 - t) := (div_le_iff₀ (sub_pos.mpr ht')).mp (le_max_right _ _)
  let R := fun n : ℕ => (A n).starProjection ((B n).starProjection ((A n).starProjection x))
  have hr : Tendsto R atTop (𝓝 (W.starProjection x)) :=
    project_varying A (project_varying B (ha x) (hb x)) (ha _)
  have hw : W.starProjection (W.starProjection x) = W.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)
  have hw' := hb (W.starProjection x)
  rw [hw] at hw'
  have hrr := project_varying A (project_varying B hr hw') (ha _)
  have hz : Tendsto (fun n => embedded (A n) (B n) t x - ((A n).starProjection x - R n))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => embedded_error (A n) (B n) x hc hl hu) ?_
    simpa using ((hr.sub hrr).norm.const_mul c)
  have h := hz.add ((ha x).sub hr)
  simpa only [sub_add_cancel, zero_add] using h

end Compression
end RiemannResearch.Analysis.CompressedSpectralCutoff
