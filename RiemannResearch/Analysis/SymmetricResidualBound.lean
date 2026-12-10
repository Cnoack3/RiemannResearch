import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

/-!
# Exact imaginary identities and symmetric residual bounds

The exact scalar identity is retained before applying Cauchy--Schwarz.
It gives a direct obstruction to approximate nonreal eigenvalues and does not
require a spectral theorem, completeness, or convergence of the operators.

The RH consumer is `RiemannResearch.RH.FullZeroResidualCriterion`.
Source: the spectral-projection formalization agenda, equations (R1)--(R4),
9 December 2026. The argument is elementary inner-product algebra.
-/

noncomputable section

open Filter
open scoped Topology

namespace RiemannResearch.Analysis.SpectralResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The exact imaginary component of a residual when the quadratic pairing
with the proposed operator image is real. The image need not be given by a
globally defined operator, so this applies directly to domain vectors. -/
theorem inner_residual_im_eq (v w : E) (z : ℂ)
    (hreal : (inner ℂ v w).im = 0) :
    (inner ℂ v (w - z • v)).im = -z.im * ‖v‖ ^ 2 := by
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_im, pow_two, hreal]

/-- A vector-level residual bound. This is valid for an unbounded operator
once `w` is its value at the domain vector `v`. -/
theorem abs_im_mul_norm_le_residual_of_real_pairing (v w : E) (z : ℂ)
    (hreal : (inner ℂ v w).im = 0) :
    |z.im| * ‖v‖ ≤ ‖w - z • v‖ := by
  have hinner : |z.im| * ‖v‖ ^ 2 ≤ ‖v‖ * ‖w - z • v‖ := by
    calc
      |z.im| * ‖v‖ ^ 2 = |(inner ℂ v (w - z • v)).im| := by
        rw [inner_residual_im_eq v w z hreal]
        simp [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
      _ ≤ ‖inner ℂ v (w - z • v)‖ := Complex.abs_im_le_norm _
      _ ≤ ‖v‖ * ‖w - z • v‖ := norm_inner_le_norm v _
  by_cases hv : v = 0
  · subst v
    simp
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    apply (mul_le_mul_iff_left₀ hvpos).mp
    nlinarith only [hinner]

/-- Symmetry supplies the real-pairing hypothesis. -/
theorem abs_im_mul_norm_le_residual (A : E →ₗ[ℂ] E)
    (hA : A.IsSymmetric) (v : E) (z : ℂ) :
    |z.im| * ‖v‖ ≤ ‖A v - z • v‖ := by
  apply abs_im_mul_norm_le_residual_of_real_pairing
  simpa using hA.im_inner_self_apply v

/-- Normalizing by the physical vector norm makes the nonreal obstruction
explicit. Zero vectors are excluded rather than hidden by total division. -/
theorem abs_im_le_normalized_residual_of_real_pairing
    (v w : E) (z : ℂ) (hv : v ≠ 0)
    (hreal : (inner ℂ v w).im = 0) :
    |z.im| ≤ ‖w - z • v‖ / ‖v‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr
  exact abs_im_mul_norm_le_residual_of_real_pairing v w z hreal

theorem abs_im_le_normalized_residual (A : E →ₗ[ℂ] E)
    (hA : A.IsSymmetric) (v : E) (z : ℂ) (hv : v ≠ 0) :
    |z.im| ≤ ‖A v - z • v‖ / ‖v‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr
  exact abs_im_mul_norm_le_residual A hA v z

/-- Vanishing normalized residuals force a real spectral parameter. The
ambient inner-product spaces may vary with the index. -/
theorem im_eq_zero_of_tendsto_normalized_residual
    {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)]
    [∀ n, InnerProductSpace ℂ (F n)]
    (v w : ∀ n, F n) (z : ℂ) (hv : ∀ n, v n ≠ 0)
    (hreal : ∀ n, (inner ℂ (v n) (w n)).im = 0)
    (hlim : Tendsto (fun n => ‖w n - z • v n‖ / ‖v n‖) atTop (𝓝 0)) :
    z.im = 0 := by
  have habs : |z.im| ≤ 0 := by
    apply ge_of_tendsto' hlim
    intro n
    exact abs_im_le_normalized_residual_of_real_pairing
      (v n) (w n) z (hv n) (hreal n)
  exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))

/-- A version for varying symmetric finite or infinite-dimensional models.
No convergence of the operators is assumed or needed. -/
theorem im_eq_zero_of_symmetric_residual_tendsto
    {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)]
    [∀ n, InnerProductSpace ℂ (F n)]
    (A : ∀ n, F n →ₗ[ℂ] F n) (hA : ∀ n, (A n).IsSymmetric)
    (v : ∀ n, F n) (z : ℂ) (hv : ∀ n, v n ≠ 0)
    (hlim : Tendsto (fun n => ‖A n (v n) - z • v n‖ / ‖v n‖)
      atTop (𝓝 0)) : z.im = 0 := by
  apply im_eq_zero_of_tendsto_normalized_residual v
    (fun n => A n (v n)) z hv _ hlim
  intro n
  simpa using (hA n).im_inner_self_apply (v n)

end RiemannResearch.Analysis.SpectralResidual
