import RiemannResearch.Analysis.HilbertNuclearNorm
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Finite orthonormal diagonal tests for the extended nuclear norm

Source: the standard finite-trace test for nuclear operators, used in the
user's harmonic Pareto regularization, 9 December 2026. Finite diagonal
tests are bounded by every nuclear representation cost. Consequently a
diverging real eigenvalue-prefix trace forces extended nuclear norm infinity.
No nonsummable real `tsum` is substituted for an infinite trace.
-/

noncomputable section
open Filter
open scoped Topology ENNReal BigOperators

namespace RiemannResearch.Analysis.HilbertNuclear

open SquareSummableSynthesis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def orthogonalPartialSum (v : ℕ → H) (s : Finset ℕ) (x : H) : H :=
  ∑ j ∈ s, inner ℂ (v j) x • v j

private theorem orthogonalPartialSum_norm_le (v : ℕ → H) (hv : Orthonormal ℂ v)
    (s : Finset ℕ) (x : H) : ‖orthogonalPartialSum v s x‖ ≤ ‖x‖ := by
  have he : ‖orthogonalPartialSum v s x‖ ^ 2 = ∑ j ∈ s, ‖inner ℂ (v j) x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (inner ℂ (∑ j ∈ s, inner ℂ (v j) x • v j)
      (∑ j ∈ s, inner ℂ (v j) x • v j)).re = _
    rw [hv.inner_sum]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change (((starRingEnd ℂ) (inner ℂ (v j) x)) * inner ℂ (v j) x).re =
      ‖inner ℂ (v j) x‖ ^ 2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have hle : ‖orthogonalPartialSum v s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [he]
    exact hv.sum_inner_products_le x
  nlinarith [norm_nonneg (orthogonalPartialSum v s x), norm_nonneg x]

private def diagonalTest (v : ℕ → H) (s : Finset ℕ) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  ∑ j ∈ s, (innerSL ℂ (v j)).comp (ContinuousLinearMap.apply ℂ H (v j))

private theorem diagonalTest_rankOne (v : ℕ → H) (s : Finset ℕ) (x y : H) :
    diagonalTest v s (rankOne x y) = inner ℂ y (orthogonalPartialSum v s x) := by
  calc
    _ = ∑ j ∈ s, inner ℂ (v j) ((rankOne x y) (v j)) := by
      simp [diagonalTest]
    _ = ∑ j ∈ s, inner ℂ y (v j) * inner ℂ (v j) x := by
      apply Finset.sum_congr rfl
      intro j hj
      change inner ℂ (v j) (inner ℂ y (v j) • x) = _
      rw [inner_smul_right]
    _ = _ := by
      simp only [orthogonalPartialSum, inner_sum, inner_smul_right]
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _

private theorem diagonalTest_rankOne_le (v : ℕ → H) (hv : Orthonormal ℂ v)
    (s : Finset ℕ) (x y : H) :
    (diagonalTest v s (rankOne x y)).re ≤ ‖x‖ * ‖y‖ := by
  rw [diagonalTest_rankOne]
  calc
    _ ≤ ‖inner ℂ y (orthogonalPartialSum v s x)‖ := Complex.re_le_norm _
    _ ≤ ‖y‖ * ‖orthogonalPartialSum v s x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * ‖x‖ := mul_le_mul_of_nonneg_left
      (orthogonalPartialSum_norm_le v hv s x) (norm_nonneg y)
    _ = _ := mul_comm _ _

theorem finite_diagonal_le_nuclear_cost (v : ℕ → H) (hv : Orthonormal ℂ v)
    (s : Finset ℕ) (D : H →L[ℂ] H) (a b : ℕ → H)
    (hc : Summable (fun j => ‖a j‖ * ‖b j‖))
    (hD : HasSum (fun j => rankOne (a j) (b j)) D) :
    (∑ j ∈ s, (inner ℂ (v j) (D (v j))).re) ≤ ∑' j, ‖a j‖ * ‖b j‖ := by
  have hp := Complex.reCLM.hasSum ((diagonalTest v s).hasSum hD)
  change HasSum (fun j => (diagonalTest v s (rankOne (a j) (b j))).re)
    ((diagonalTest v s D).re) at hp
  calc
    _ = (diagonalTest v s D).re := by simp [diagonalTest, Complex.re_sum]
    _ = ∑' j, (diagonalTest v s (rankOne (a j) (b j))).re := hp.tsum_eq.symm
    _ ≤ _ := hp.summable.tsum_le_tsum
      (fun j => diagonalTest_rankOne_le v hv s (a j) (b j)) hc

/-- Every finite orthonormal real-diagonal test is bounded by the extended
nuclear norm, including when that norm is infinite. -/
theorem finite_diagonal_le_traceNorm (v : ℕ → H) (hv : Orthonormal ℂ v)
    (s : Finset ℕ) (D : H →L[ℂ] H) :
    ENNReal.ofReal (∑ j ∈ s, (inner ℂ (v j) (D (v j))).re) ≤ traceNorm D := by
  unfold traceNorm
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hc => le_iInf fun hD => ?_
  exact ENNReal.ofReal_le_ofReal (finite_diagonal_le_nuclear_cost v hv s D a b hc hD)

/-- Diverging real eigenvalue prefixes force infinite extended trace norm.
Only the displayed eigenvectors are used; no full spectral description is asserted. -/
theorem traceNorm_eq_top_of_eigenvalue_prefix (v : ℕ → H) (hv : Orthonormal ℂ v)
    (D : H →L[ℂ] H) (θ : ℕ → ℝ)
    (hmode : ∀ j, D (v j) = (θ j : ℂ) • v j)
    (hdiv : Tendsto (fun N => ∑ j ∈ Finset.range N, θ j) atTop atTop) :
    traceNorm D = ⊤ := by
  have hb (N : ℕ) : ENNReal.ofReal (∑ j ∈ Finset.range N, θ j) ≤ traceNorm D := by
    have he : (∑ j ∈ Finset.range N, (inner ℂ (v j) (D (v j))).re) =
        ∑ j ∈ Finset.range N, θ j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hmode j, inner_smul_right, orthonormal_iff_ite.mp hv j j]
      simp
    have hh := finite_diagonal_le_traceNorm v hv (Finset.range N) D
    rw [he] at hh
    exact hh
  apply top_unique
  exact le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp hdiv)
    (Filter.Eventually.of_forall hb)

end RiemannResearch.Analysis.HilbertNuclear
