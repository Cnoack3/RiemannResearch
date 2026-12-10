import RiemannResearch.Analysis.PositiveOccupationResolvent
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basis traces of restricted occupation operators

Parseval and nonnegative Fubini compute the trace of a local compression and
the Hilbert–Schmidt energy of the map from the window to the ambient space.
Only the restricted weighted columns need to be square summable.
The ambient orthonormal family can be incomplete.
-/

noncomputable section
namespace RiemannResearch.Analysis.PositiveOccupation
variable {H G ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

omit [CompleteSpace G] in
private theorem basis_sq_sum (b : HilbertBasis ι ℂ G) (x : G) :
    HasSum (fun i => ‖inner ℂ x (b i)‖ ^ 2) (‖x‖ ^ 2) := by
  have he : (fun i => ‖inner ℂ x (b i)‖ ^ 2) = fun i => ‖b.repr x i‖ ^ 2 := by
    funext i
    rw [b.repr_apply_apply, norm_inner_symm]
  rw [he, ← b.repr.norm_map x, SquareSummableSynthesis.norm_sq]
  exact (SquareSummableSynthesis.summable_sq (b.repr x)).hasSum

theorem compression_basis_hasSum (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1)
    (R : H →L[ℂ] G) (b : HilbertBasis ι ℂ G)
    (hlocal : Summable (fun j => θ j * ‖R (v j)‖ ^ 2)) :
    HasSum (fun i => (inner ℂ (b i) (compression v hv θ h0 h1 R (b i))).re)
      (∑' j, θ j * ‖R (v j)‖ ^ 2) := by
  let a (j : ℕ) (i : ι) := θ j * ‖inner ℂ (R (v j)) (b i)‖ ^ 2
  have hj (j : ℕ) : HasSum (a j) (θ j * ‖R (v j)‖ ^ 2) :=
    (basis_sq_sum b (R (v j))).mul_left (θ j)
  have hp : Summable (Function.uncurry a) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (h0 p.1) (sq_nonneg _))).2
      ⟨fun j => (hj j).summable, ?_⟩
    exact hlocal.congr (fun j => (hj j).tsum_eq.symm)
  have hswap : Summable (fun i => ∑' j, a j i) :=
    ((summable_prod_of_nonneg (f := fun p : ι × ℕ => a p.2 p.1)
      (fun p => mul_nonneg (h0 p.2) (sq_nonneg _))).1 hp.prod_symm).2
  have hq (i : ι) :
      (inner ℂ (b i) (compression v hv θ h0 h1 R (b i))).re = ∑' j, a j i := by
    change (inner ℂ (b i) (R (operator v hv θ h0 h1 (R.adjoint (b i))))).re = _
    rw [← R.adjoint_inner_left, operator_quadratic, SquareSummableSynthesis.norm_sq]
    simp only [analysis_apply, column_inner_norm_sq v θ h0]
    simp only [R.adjoint_inner_right, a]
  have he : (∑' i, ∑' j, a j i) = ∑' j, θ j * ‖R (v j)‖ ^ 2 :=
    hp.tsum_comm.trans (tsum_congr fun j => (hj j).tsum_eq)
  rw [funext hq, ← he]
  exact hswap.hasSum

theorem squareWeight_le (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1)
    (j : ℕ) : θ j ^ 2 ≤ θ j := by
  nlinarith [mul_nonneg (h0 j) (sub_nonneg.mpr (h1 j))]

/-- Squaring the actual operator squares the occupations, including its
action on vectors outside the closed mode span. -/
theorem operator_square_apply (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1) (x : H) :
    operator v hv θ h0 h1 (operator v hv θ h0 h1 x) =
      operator v hv (fun j => θ j ^ 2) (fun j => sq_nonneg _)
        (fun j => (squareWeight_le θ h0 h1 j).trans (h1 j)) x := by
  have hs := (operator v hv θ h0 h1).hasSum (operator_weighted_expansion v hv θ h0 h1 x)
  simp only [map_smul, operator_eigenvector, smul_smul] at hs
  apply hs.unique
  convert (operator_weighted_expansion v hv (fun j => θ j ^ 2)
    (fun j => sq_nonneg _) (fun j => (squareWeight_le θ h0 h1 j).trans (h1 j)) x) using 1
  funext j
  push_cast
  congr 1
  ring

/-- The full image of a window under the occupation operator has this
Hilbert–Schmidt energy. The HasSum statement includes its finiteness. -/
theorem restricted_image_hasSum (v : ℕ → H) (hv : Orthonormal ℂ v)
    (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1)
    (R : H →L[ℂ] G) (b : HilbertBasis ι ℂ G)
    (hloc : Summable (fun j => θ j * ‖R (v j)‖ ^ 2)) :
    HasSum (fun i => ‖operator v hv θ h0 h1 (R.adjoint (b i))‖ ^ 2)
      (∑' j, θ j ^ 2 * ‖R (v j)‖ ^ 2) := by
  have hs := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (sq_nonneg (θ j)) (sq_nonneg ‖R (v j)‖))
    (fun j => mul_le_mul_of_nonneg_right (squareWeight_le θ h0 h1 j) (sq_nonneg _)) hloc
  convert (compression_basis_hasSum v hv (fun j => θ j ^ 2) (fun j => sq_nonneg _)
    (fun j => (squareWeight_le θ h0 h1 j).trans (h1 j)) R b hs) using 1
  funext i
  change ‖operator v hv θ h0 h1 (R.adjoint (b i))‖ ^ 2 =
    (inner ℂ (b i) (R (operator v hv _ _ _ (R.adjoint (b i))))).re
  rw [← R.adjoint_inner_left, ← operator_square_apply v hv θ h0 h1,
    ← (operator v hv θ h0 h1).adjoint_inner_left, operator_adjoint]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

end RiemannResearch.Analysis.PositiveOccupation
