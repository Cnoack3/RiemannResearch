import RiemannResearch.Analysis.PrimeGramCurvature
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Shifted Hilbert determinants of the coalescing prime columns

Elimination at the first moment gives a positive recursion for every real
shift and every finite rank, including the ordered-simplex shift by three.
-/
noncomputable section
open Matrix Finset
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

def hilbertMoment (a : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ 1 / (a + (i.val : ℝ) + j.val)

theorem hilbert_pivot (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (hilbertMoment a (n+1)).det = (1/a) *
      (∏ i : Fin n, ((i.val:ℝ)+1)/(a+i.val+1))^2 * (hilbertMoment (a+2) n).det := by
  classical
  let A := hilbertMoment a (n+1)
  let c : Fin (n+1) → ℝ := Fin.cases 0 (fun i ↦ -a/(a + (i.val:ℝ)+1))
  let R : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j ↦ A i j + c i * A 0 j
  have he : R.det = A.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ ↦ rfl)
  have h00 : R 0 0 = 1/a := by simp [R,c,A,hilbertMoment]
  have hz (i : Fin n) : R i.succ 0 = 0 := by
    simp [R,c,A,hilbertMoment]
    push_cast
    field_simp [ha.ne', show a+(i.val:ℝ)+1 ≠ 0 by positivity] <;> ring
  let d := fun i : Fin n ↦ ((i.val:ℝ)+1)/(a+i.val+1)
  have hr : R.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j ↦ d i * (Matrix.of (fun p q ↦ d q * hilbertMoment (a+2) n p q)) i j) := by
    ext i j
    simp [R,c,A,d,hilbertMoment]
    push_cast
    field_simp <;> first | positivity | ring
  have hminor : (R.submatrix Fin.succ Fin.succ).det =
      (∏ i, d i)^2 * (hilbertMoment (a+2) n).det := by
    rw [hr, Matrix.det_mul_column, Matrix.det_mul_row]
    ring
  change A.det = _
  rw [← he, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hsucc : (0 : Fin (n+1)).succAbove = Fin.succ := by funext i; simp
  simp only [hsucc, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, h00, hminor]
  ring

theorem hilbert_det_pos (n : ℕ) {a : ℝ} (ha : 0 < a) :
    0 < (hilbertMoment a n).det := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [hilbert_pivot n ha]
    have hp : 0 < ∏ i : Fin n, ((i.val:ℝ)+1)/(a+i.val+1) :=
      Finset.prod_pos fun i _ ↦ by positivity
    exact mul_pos (mul_pos (one_div_pos.mpr ha) (pow_pos hp _)) (ih (by positivity))

theorem hilbert_det_two : (hilbertMoment 1 2).det = 1/12 := by
  norm_num [Matrix.det_fin_two, hilbertMoment, Fin.isValue]
theorem hilbert_det_three : (hilbertMoment 1 3).det = 1/2160 := by
  norm_num [Matrix.det_fin_three, hilbertMoment, Fin.isValue]
theorem ordered_pair_simplex_moment : (hilbertMoment 3 2).det = 1/240 := by
  norm_num [Matrix.det_fin_two, hilbertMoment, Fin.isValue]

end RiemannResearch.Analysis.PrimeGramCurvature
