import RiemannResearch.Analysis.GramResidualBound
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Exact dual Gram residuals in the physical metric

Source: Section 4 of the user-provided spectral-projection agenda.
The signed residual identity gives an exact positive remainder after an
imaginary shift of the dual vector. It yields the inverse-Gram estimate and
the action-form estimate even for semidefinite metrics.
-/

namespace RiemannResearch.Analysis.SpectralResidual

open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact dual residual identity. If G is invertible, d is the inverse-Gram
image of the residual and its energy is the dual squared norm. -/
theorem gram_dual_residual_exact {G H : E →ₗ[ℂ] E}
    (hG : G.IsSymmetric) (hH : H.IsSymmetric) (c d : E) (z : ℂ)
    (hd : G d = H c - z • G c) :
    (inner ℂ (d + ((z.im : ℂ) * Complex.I) • c)
      (G (d + ((z.im : ℂ) * Complex.I) • c))).re =
      (inner ℂ d (G d)).re - z.im ^ 2 * (inner ℂ c (G c)).re := by
  have hcross : (inner ℂ c (G d)).im = -z.im * (inner ℂ c (G c)).re := by
    rw [hd]
    exact inner_gram_residual_im_eq c (H c) (G c) z
      (by simpa using hH.im_inner_self_apply c) (by simpa using hG.im_inner_self_apply c)
  have hswap : (inner ℂ d (G c)).im = -(inner ℂ c (G d)).im := by
    have h : (inner ℂ (G d) c).im = -(inner ℂ c (G d)).im :=
      inner_im_symm (𝕜 := ℂ) (G d) c
    rwa [hG d c] at h
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im]
  simp only [hswap, hcross]
  ring

/-- The dual Gram residual bounds the imaginary displacement, including on a
semidefinite Gram space whenever the residual has a Gram representative. -/
theorem sq_im_mul_gram_le_dual_residual {G H : E →ₗ[ℂ] E}
    (hG : G.IsSymmetric) (hH : H.IsSymmetric)
    (hpos : ∀ x : E, 0 ≤ (inner ℂ x (G x)).re) (c d : E) (z : ℂ)
    (hd : G d = H c - z • G c) :
    z.im ^ 2 * (inner ℂ c (G c)).re ≤ (inner ℂ d (G d)).re := by
  apply sub_nonneg.mp
  rw [← gram_dual_residual_exact hG hH c d z hd]
  exact hpos _

/-- If the form of G T is Hermitian, the Gram norm of the action residual
controls the imaginary displacement even in the presence of a null space. -/
theorem sq_im_mul_gram_le_action_residual {G T : E →ₗ[ℂ] E}
    (hG : G.IsSymmetric) (hGT : (G.comp T).IsSymmetric)
    (hpos : ∀ x : E, 0 ≤ (inner ℂ x (G x)).re) (c : E) (z : ℂ) :
    z.im ^ 2 * (inner ℂ c (G c)).re ≤
      (inner ℂ (T c - z • c) (G (T c - z • c))).re :=
  sq_im_mul_gram_le_dual_residual hG hGT hpos c (T c - z • c) z
    (by simp only [map_sub, map_smul, LinearMap.comp_apply])

/-- The inverse-Gram bound for a nonsingular Hermitian Gram matrix in
Euclidean coordinates. The right side is the physical dual energy. -/
theorem matrix_sq_im_mul_gram_le_inverse_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Matrix ι ι ℂ} (hG : G.PosSemidef) (hH : H.IsHermitian)
    (hunit : IsUnit G.det) (c : EuclideanSpace ℂ ι) (z : ℂ) :
    let r := H.toEuclideanLin c - z • G.toEuclideanLin c
    z.im ^ 2 * (inner ℂ c (G.toEuclideanLin c)).re ≤
      (inner ℂ r ((G⁻¹).toEuclideanLin r)).re := by
  dsimp only
  let r := H.toEuclideanLin c - z • G.toEuclideanLin c
  let d := (G⁻¹).toEuclideanLin r
  let toCLM := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have hd : G.toEuclideanLin d = r := by
    change toCLM G (toCLM (G⁻¹) r) = r
    rw [← mul_apply_eq_comp, ← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
    rfl
  have hg := Matrix.isPositive_toEuclideanLin_iff.mpr hG
  have h := sq_im_mul_gram_le_dual_residual hg.isSymmetric
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) hg.re_inner_nonneg_right c d z hd
  have hre : (inner ℂ d r).re = (inner ℂ r d).re := inner_re_symm (𝕜 := ℂ) d r
  rw [hd, hre] at h
  exact h

end RiemannResearch.Analysis.SpectralResidual
