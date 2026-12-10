import RiemannResearch.Analysis.SymmetricResidualBound
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.Linarith

/-!
# Residual bounds for symmetric partial operators

Domain membership is retained in the type of each test vector. Symmetry is
`A.IsFormalAdjoint A`, the existing Mathlib predicate for the inner-product
identity on domain vectors. Neither completeness, density of the domain,
nor self-adjointness is needed for this residual obstruction.

The RH consumer is `full_zero_partial_residual_implies_rh` in
`RiemannResearch.RH.FullZeroResidualCriterion`.
Source: the spectral-projection formalization agenda, equations (R1)--(R4),
9 December 2026; the proof uses conjugate symmetry and Cauchy--Schwarz.
-/

noncomputable section

open Filter
open scoped Topology

namespace RiemannResearch.Analysis.SpectralResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The quadratic pairing of a symmetric partial operator is real at each
vector in its domain. -/
theorem partial_inner_self_apply_im (A : E →ₗ.[ℂ] E)
    (hA : A.IsFormalAdjoint A) (v : A.domain) :
    (inner ℂ (v : E) (A v)).im = 0 := by
  have hsym : (inner ℂ (A v) (v : E)).im =
      (inner ℂ (v : E) (A v)).im := congrArg Complex.im (hA v v)
  have hanti : (inner ℂ (A v) (v : E)).im =
      -(inner ℂ (v : E) (A v)).im := by
    simpa using (inner_im_symm (𝕜 := ℂ) (A v) (v : E))
  linarith only [hsym, hanti]

/-- Exact imaginary residual identity, with the operator evaluated only at
the supplied domain vector. -/
theorem inner_partial_residual_im_eq (A : E →ₗ.[ℂ] E)
    (hA : A.IsFormalAdjoint A) (v : A.domain) (z : ℂ) :
    (inner ℂ (v : E) (A v - z • (v : E))).im =
      -z.im * ‖(v : E)‖ ^ 2 := by
  exact inner_residual_im_eq (v : E) (A v) z
    (partial_inner_self_apply_im A hA v)

/-- The nonreal residual obstruction for a possibly unbounded symmetric
operator. The residual is measured in the ambient Hilbert-space norm. -/
theorem abs_im_mul_norm_le_partial_residual (A : E →ₗ.[ℂ] E)
    (hA : A.IsFormalAdjoint A) (v : A.domain) (z : ℂ) :
    |z.im| * ‖(v : E)‖ ≤ ‖A v - z • (v : E)‖ := by
  exact abs_im_mul_norm_le_residual_of_real_pairing (v : E) (A v) z
    (partial_inner_self_apply_im A hA v)

/-- The ambient norm is positive under the explicit nonzero-vector
hypothesis; no graph norm or unspecified total extension is introduced. -/
theorem abs_im_le_normalized_partial_residual (A : E →ₗ.[ℂ] E)
    (hA : A.IsFormalAdjoint A) (v : A.domain) (z : ℂ)
    (hv : (v : E) ≠ 0) :
    |z.im| ≤ ‖A v - z • (v : E)‖ / ‖(v : E)‖ := by
  exact abs_im_le_normalized_residual_of_real_pairing (v : E) (A v) z hv
    (partial_inner_self_apply_im A hA v)

/-- Vanishing normalized residuals for domain vectors force a real
parameter. Both the ambient spaces and the partial operators may vary. -/
theorem im_eq_zero_of_partial_symmetric_residual_tendsto
    {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)]
    [∀ n, InnerProductSpace ℂ (F n)]
    (A : ∀ n, F n →ₗ.[ℂ] F n)
    (hA : ∀ n, (A n).IsFormalAdjoint (A n))
    (v : ∀ n, (A n).domain) (z : ℂ)
    (hv : ∀ n, (v n : F n) ≠ 0)
    (hlim : Tendsto (fun n =>
      ‖A n (v n) - z • (v n : F n)‖ / ‖(v n : F n)‖)
      atTop (𝓝 0)) : z.im = 0 := by
  apply im_eq_zero_of_tendsto_normalized_residual
    (fun n => (v n : F n)) (fun n => A n (v n)) z hv _ hlim
  intro n
  exact partial_inner_self_apply_im (A n) (hA n) (v n)

end RiemannResearch.Analysis.SpectralResidual
