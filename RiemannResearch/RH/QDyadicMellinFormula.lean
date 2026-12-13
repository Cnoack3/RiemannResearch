import RiemannResearch.RH.QDyadicMellinInterpolation
import RiemannResearch.RH.QRealMellinInterpolation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
# Product formulas for the dyadic Mellin matrix

Source: user-provided geometric-basis argument. Taking consecutive
column differences gives its exact determinant, with all row and column
factors restored. Lagrange interpolation on the grid augmented by 1
gives the normalized residue coefficients as finite products and sums.
-/

noncomputable section
namespace RiemannResearch.RH.QRealMellinInterpolation

variable {m : ℕ}

/-- Successive column differences give the ordinary Vandermonde determinant
after removing the factor 1 - x from each row. -/
theorem normalized_dyadic_det (x : Fin m → ℝ) :
    (Matrix.of (fun i j : Fin m => 1 - x i ^ (j.val + 1))).det =
      (∏ i, (1 - x i)) * (Matrix.vandermonde x).det := by
  rw [← Matrix.det_mul_column]
  cases m with
  | zero => simp
  | succ n =>
    apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
    · intro i
      simp [Matrix.vandermonde_apply]
    · intro i j
      simp only [Matrix.of_apply, Matrix.vandermonde_apply, Fin.val_succ, Fin.val_castSucc]
      ring

theorem dyadicMatrix_det (m : ℕ) :
    (sampleMatrix (dyadic m) m).det =
      (∏ j : Fin m, (1 : ℝ) / 2 ^ (j.val + 1)) *
        ((∏ i : Fin m, rowFactor i.val) *
          ((∏ i : Fin m, (1 - abscissa i.val)) *
            (Matrix.vandermonde (fun i : Fin m => abscissa i.val)).det)) := by
  let x := fun i : Fin m => abscissa i.val
  let A := Matrix.of (fun i j : Fin m => 1 - x i ^ (j.val + 1))
  let B := Matrix.of (fun i j : Fin m => rowFactor i.val * A i j)
  have he : sampleMatrix (dyadic m) m =
      Matrix.of (fun i j : Fin m => ((1 : ℝ) / 2 ^ (j.val + 1)) * B i j) := by
    ext i j
    rw [sampleMatrix, dyadic, sample_dyadic]
    simp only [B, A, x, Matrix.of_apply]
    ring
  rw [he, Matrix.det_mul_row]
  unfold B
  rw [Matrix.det_mul_column]
  unfold A
  rw [normalized_dyadic_det]

/-- Polynomial passing through (1,0) and the row-normalized observations. -/
def cardinalPolynomial (b : Fin m → ℝ) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ (grid m)
    (Fin.cons 0 (fun j => b j / rowFactor j.val))

theorem polynomialCoeffs_cardinal (b : Fin m → ℝ) (j : Fin (m + 1)) :
    polynomialCoeffs b j = (cardinalPolynomial b).coeff j.val := by
  let r : Fin (m + 1) → ℝ := Fin.cons 0 (fun i => b i / rowFactor i.val)
  have hi : Set.InjOn (grid m) (↑(Finset.univ : Finset (Fin (m + 1)))) :=
    (grid_injective m).injOn
  have hd : (cardinalPolynomial b).natDegree < m + 1 := by
    apply Nat.lt_succ_of_le
    apply Polynomial.natDegree_le_of_degree_le
    simpa only [cardinalPolynomial, r, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] using
      Lagrange.degree_interpolate_le r hi
  have he : (Matrix.vandermonde (grid m)).mulVec
      (fun i => (cardinalPolynomial b).coeff i.val) = r := by
    funext i
    have h := Lagrange.eval_interpolate_at_node r hi (Finset.mem_univ i)
    change (cardinalPolynomial b).eval (grid m i) = r i at h
    rw [Polynomial.eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range] at h
    simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using h
  have hd' := Matrix.det_vandermonde_ne_zero_iff.mpr (grid_injective m)
  change (Matrix.vandermonde (grid m))⁻¹.mulVec r j = _
  rw [← he, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd'), Matrix.one_mulVec]

/-- Explicit finite sum of products, involving no matrix inverse. -/
theorem dyadicCoeffs_product (b : Fin m → ℝ) (j : Fin m) :
    dyadicCoeffs b j = -(2 : ℝ) ^ (j.val + 1) *
      (∑ i : Fin m, Polynomial.C (b i / rowFactor i.val) *
        ∏ t ∈ Finset.univ.erase i.succ,
          Polynomial.C (grid m i.succ - grid m t)⁻¹ *
            (Polynomial.X - Polynomial.C (grid m t))).coeff (j.val + 1) := by
  rw [dyadicCoeffs, polynomialCoeffs_cardinal, cardinalPolynomial,
    Lagrange.interpolate_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_mul, zero_add, Fin.val_succ,
    Lagrange.basis, Lagrange.basisDivisor]

end RiemannResearch.RH.QRealMellinInterpolation
