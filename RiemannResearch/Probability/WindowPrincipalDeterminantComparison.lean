import RiemannResearch.Probability.WindowTraceDeterminantComparison
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Ordered count determinants across principal submatrices

The square-root image of a coordinate selection is Loewner ordered below
the original kernel. Sylvester's determinant identity transfers the
comparison to the smaller principal matrix. This allows the ordered trace
gap estimate to compare nested sparse Mellin dictionaries.
-/

noncomputable section

namespace RiemannResearch.WindowComparison

open Matrix RHLinalg
open scoped BigOperators ComplexOrder MatrixOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A principal block has a Gram representative in the same dimension,
dominated by the full matrix, with the same count determinant at every weight. -/
theorem principal_lift {Q : Mat κ} (hQ : Q.PosSemidef) (e : ι ↪ κ) :
    ∃ C : Mat κ, C.PosSemidef ∧ (Q - C).PosSemidef ∧
      rtrace (Q - C) = rtrace Q - rtrace (Q.submatrix e e) ∧
      ∀ w : ℂ, (1 + w • C).det = (1 + w • Q.submatrix e e).det := by
  classical
  let S := CFC.sqrt Q
  let J : Matrix κ ι ℂ := (1 : Mat κ).submatrix id e
  let T := S * J
  let C := T * Tᴴ
  have hS : S * S = Q := by simpa only [pow_two] using CFC.sq_sqrt Q hQ.nonneg
  have hSs : Sᴴ = S := (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq
  have hJ (i : κ) (j : ι) : J i j = if i = e j then 1 else 0 := by
    simp [J, Matrix.one_apply]
  have hJc (i : ι) (j : κ) : Jᴴ i j = if j = e i then 1 else 0 := by
    by_cases h : j = e i
    · rw [Matrix.conjTranspose_apply, hJ, if_pos h, star_one]
    · rw [Matrix.conjTranspose_apply, hJ, if_neg h, star_zero]
  have hsub : Tᴴ * T = Q.submatrix e e := by
    have hleft : Jᴴ * Q = Q.submatrix e id := by
      ext i j
      change (∑ k, Jᴴ i k * Q k j) = Q (e i) j
      simp only [hJc, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (e i)]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    have hright (B : Matrix ι κ ℂ) : B * J = B.submatrix id e := by
      ext i j
      simp [Matrix.mul_apply, hJ, mul_ite]
    calc
      _ = Jᴴ * (S * S) * J := by
        change (S * J)ᴴ * (S * J) = _
        simp only [Matrix.conjTranspose_mul, hSs, Matrix.mul_assoc]
      _ = _ := by rw [hS, hleft, hright]; rfl
  have hJJ : J * Jᴴ = diagonal (fun i => if i ∈ Set.range e then (1 : ℂ) else 0) := by
    ext i j
    simp only [Matrix.mul_apply, hJ, hJc]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      have hsingle : (∑ k, (if e a = e k then (1 : ℂ) else 0) *
          (if j = e k then 1 else 0)) = (if j = e a then 1 else 0) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hk
          have hneq : e a ≠ e k := fun h => hk (e.injective h).symm
          simp [hneq]
        · simp
      rw [hsingle, Matrix.diagonal_apply]
      by_cases hj : j = e a
      · subst j
        simp
      · rw [if_neg hj, if_neg (fun h => hj h.symm)]
    · have hi' (a : ι) : i ≠ e a := fun h => hi ⟨a, h.symm⟩
      rw [Matrix.diagonal_apply, if_neg hi]
      simp [hi']
  have hmask : (1 - J * Jᴴ).PosSemidef := by
    rw [hJJ, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases hi : i ∈ Set.range e <;> simp [hi]
  have hgap : (Q - C).PosSemidef := by
    have he : Q - C = Sᴴ * (1 - J * Jᴴ) * S := by
      change Q - (S * J) * (S * J)ᴴ = _
      rw [Matrix.conjTranspose_mul, hSs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hS]
      simp only [Matrix.mul_assoc]
    rw [he]
    exact hmask.conjTranspose_mul_mul_same S
  refine ⟨C, Matrix.posSemidef_self_mul_conjTranspose T, hgap, ?_, ?_⟩
  · change (Matrix.trace (Q - T * Tᴴ)).re = _
    rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm T Tᴴ, hsub]
    rfl
  · intro w
    simpa only [Matrix.smul_mul, Matrix.mul_smul, hsub, C] using
      Matrix.det_one_add_mul_comm (w • T) Tᴴ

/-- The rank-independent two-sided determinant estimate for a principal
submatrix of a positive contraction. The trace increment is exact. -/
theorem thinnedVoidDet_principal_trace_gap_bounds {Q : Mat κ}
    (hQ : Q.PosSemidef) (hI : (1 - Q).PosSemidef) (e : ι ↪ κ)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let A := Q.submatrix e e
    q * thinnedVoidDet Q q * (rtrace Q - rtrace A) ≤ thinnedVoidDet A q - thinnedVoidDet Q q ∧
      thinnedVoidDet A q - thinnedVoidDet Q q ≤ q * (rtrace Q - rtrace A) := by
  obtain ⟨C,hC,hgap,htr,he⟩ := principal_lift hQ e
  have hdet : thinnedVoidDet C q = thinnedVoidDet (Q.submatrix e e) q := by
    unfold thinnedVoidDet
    congr 1
    simpa only [neg_smul, ← sub_eq_add_neg] using he (-(q : ℂ))
  have h := thinnedVoidDet_trace_gap_bounds hC hQ hgap hI hq
  rw [htr, hdet] at h
  exact h

end RiemannResearch.WindowComparison
