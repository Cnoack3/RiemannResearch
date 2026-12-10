import RiemannResearch.Analysis.PrimeGramPhaseBound
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating an alternant over an interlacing box

Section 3 of `PRIME_ORDINATE_GRAM_CURVATURE.md` uses successive row
differences to reduce the rank. The intervals may have zero length.
-/
noncomputable section
open Matrix Finset Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

/-- Product of the intervals between consecutive coordinates of the outer row. -/
def interlacingBox {n : ℕ} (x : Fin (n+1) → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦ volume.restrict (Ioc (x i.castSucc) (x i.succ))

theorem det_adjacent_differences {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (h : ∀ i, A i 0 = 1) :
    A.det = (Matrix.of fun i j : Fin n ↦ A i.succ j.succ - A i.castSucc j.succ).det := by
  classical
  let D : Matrix (Fin (n+1)) (Fin (n+1)) K := Matrix.of fun i j ↦
    (if j = i then 1 else 0) - Fin.cases 0 (fun a ↦ if j = a.castSucc then 1 else 0) i
  have ht : D.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    refine Fin.cases ?_ (fun a ↦ ?_) i hij
    · intro hj
      simp [D, ne_of_gt hj]
    · intro hj
      have hj' : j ≠ a.castSucc := ne_of_gt ((show a.castSucc < a.succ from Fin.castSucc_lt_succ).trans hj)
      simp [D, ne_of_gt hj, hj']
  have hdiag (i : Fin (n+1)) : D i i = 1 := by
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · simp [D]
    · simp [D, ne_of_gt (show a.castSucc < a.succ from Fin.castSucc_lt_succ)]
  have hd : D.det = 1 := by rw [Matrix.det_of_isLowerTriangular D ht]; simp [hdiag]
  have hzero (j : Fin (n+1)) : (D*A) 0 j = A 0 j := by
    simp [D, Matrix.mul_apply, ite_mul]
  have hsucc (i : Fin n) (j : Fin (n+1)) :
      (D*A) i.succ j = A i.succ j - A i.castSucc j := by
    simp [D, Matrix.mul_apply, sub_mul, ite_mul, Finset.sum_sub_distrib]
  have he : ((D*A).submatrix Fin.succ Fin.succ) =
      Matrix.of fun i j : Fin n ↦ A i.succ j.succ - A i.castSucc j.succ := by
    ext i j
    exact hsucc _ _
  calc
    A.det = (D*A).det := by rw [Matrix.det_mul, hd, one_mul]
    _ = _ := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp [hzero, hsucc, h, he]

/-- Integrate one variable in each column of a determinant. -/
theorem integral_column_det {K : Type*} [RCLike K] {n : ℕ}
    (μ : Fin n → Measure ℝ) [∀ j, SigmaFinite (μ j)]
    (f : Fin n → Fin n → ℝ → K) (hf : ∀ i j, Integrable (f i j) (μ j)) :
    (∫ y : Fin n → ℝ, (Matrix.of fun i j ↦ f i j (y j)).det ∂Measure.pi μ) =
      (Matrix.of fun i j ↦ ∫ t, f i j t ∂μ j).det := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply]
  rw [integral_finsetSum _ (fun σ _ ↦ (Integrable.fintype_prod (fun j ↦ hf (σ j) j)).const_mul _)]
  simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]

/-- Apply the fundamental theorem of calculus in each row of the minor. -/
theorem interlacing_det_integral {K : Type*} [RCLike K] {n : ℕ}
    (x : Fin (n+1) → ℝ) (hx : Monotone x)
    (F : Fin (n+1) → ℝ → K) (f : Fin n → ℝ → K)
    (h0 : ∀ t, F 0 t = 1) (hf : ∀ j, Continuous (f j))
    (hder : ∀ j t, HasDerivAt (F j.succ) (f j t) t) :
    (Matrix.of fun i j ↦ F j (x i)).det =
      ∫ y : Fin n → ℝ, (Matrix.of fun i j ↦ f j (y i)).det ∂interlacingBox x := by
  classical
  let μ := fun (i : Fin n) ↦ volume.restrict (Ioc (x i.castSucc) (x i.succ))
  have hlo (i : Fin n) := hx (show i.castSucc < i.succ from Fin.castSucc_lt_succ).le
  have hi (j i : Fin n) : Integrable (f j) (μ i) := ((hf j).intervalIntegrable _ _).1
  have hv (j i : Fin n) : (∫ t, f j t ∂μ i) = F j.succ (x i.succ)-F j.succ (x i.castSucc) := by
    rw [← intervalIntegral.integral_of_le (hlo i)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder j t) ((hf j).intervalIntegrable _ _)
  have H := integral_column_det μ (fun j _ ↦ f j) hi
  simp_rw [hv] at H
  rw [det_adjacent_differences _ (fun i ↦ h0 (x i))]
  calc
    _ = (Matrix.of fun j i : Fin n ↦ F j.succ (x i.succ)-F j.succ (x i.castSucc)).det :=
      (Matrix.det_transpose _).symm
    _ = _ := H.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ Matrix.det_transpose _))

/-- The divided monomial alternant has unit interlacing normalization. -/
def dividedAlternant {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i (j : Fin n) ↦ (x i)^j.val / (j.val.factorial : ℝ)).det

theorem dividedAlternant_eq {n : ℕ} (x : Fin n → ℝ) :
    dividedAlternant x = (Matrix.vandermonde x).det * ∏ j : Fin n, (1/(j.val.factorial:ℝ)) := by
  have hm : (Matrix.of fun i (j : Fin n) ↦ (x i)^j.val / (j.val.factorial : ℝ)) =
      (Matrix.vandermonde x) * Matrix.diagonal (fun j : Fin n ↦ 1/(j.val.factorial:ℝ)) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.vandermonde_apply, div_eq_mul_inv]
  rw [dividedAlternant, hm, Matrix.det_mul, Matrix.det_diagonal]

theorem interlacing_mass {n : ℕ} (x : Fin (n+1) → ℝ) (hx : Monotone x) :
    dividedAlternant x = ∫ y, dividedAlternant y ∂interlacingBox x := by
  apply interlacing_det_integral x hx
      (fun j t ↦ t^j.val / (j.val.factorial:ℝ)) (fun j t ↦ t^j.val / (j.val.factorial:ℝ))
  · simp
  · intro j
    fun_prop
  · intro j t
    convert ((hasDerivAt_pow (j.val+1) t).div_const ((j.val+1).factorial:ℝ)) using 1
    all_goals simp only [Fin.val_succ, Nat.add_one_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    all_goals field_simp <;> ring

end RiemannResearch.Analysis.PrimeGramCurvature
