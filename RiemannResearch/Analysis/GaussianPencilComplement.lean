/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Real.Basic

/-! # Exact complementary determinant for a weighted Gram pencil

Source: Gaussian determinant pencil, finite comparison step. The proof
uses Sylvester's determinant identity (Mathlib's
`Matrix.det_one_add_mul_comm`) after factoring on the left.
Neither a spectral inequality nor an analytic limit is assumed or proved.
-/

namespace PrimeAiryZS05
open Matrix

/-- Expose the determinant on the complementary space when `G = Xᵀ * X`.
The identity only needs a right inverse and an equation for the weight. -/
theorem pencil_complement {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (G C : Matrix (Fin n) (Fin n) ℝ)
    (V T : Matrix (Fin m) (Fin m) ℝ)
    (hG : G * C = 1) (hV : (1 + V) * T = V) :
    (G + Xᵀ * V * X).det =
      G.det * (1 + V).det * (1 - T * (1 - X * C * Xᵀ)).det := by
  have h1 : G * (1 + C * Xᵀ * (V * X)) = G + Xᵀ * V * X := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc G (C * Xᵀ) (V * X),
      ← Matrix.mul_assoc G C Xᵀ, hG,
      Matrix.one_mul, Matrix.mul_assoc Xᵀ V X]
  have h2 : (1 + V) * (1 - T * (1 - X * C * Xᵀ)) = 1 + V * X * (C * Xᵀ) := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, hV, mul_sub, mul_one,
      add_sub_assoc, sub_sub_cancel]
    simp only [Matrix.mul_assoc]
  rw [← h1, Matrix.det_mul, Matrix.det_one_add_mul_comm (C * Xᵀ) (V * X),
    ← h2, Matrix.det_mul, mul_assoc]

end PrimeAiryZS05
