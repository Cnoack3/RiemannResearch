/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic

/-! # Factored residual in the squared-weight Schur complement

For the Gaussian pencil take Y = VX and C a right inverse of XᵀX.
The factorization with k columns is a hypothesis here. Rows may repeat.
-/

namespace PrimeAiryZS05
open Matrix

/-- Recover both the residual Gram matrix and its exact contribution to the trace. -/
theorem schur_correction {m n k : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ)
    (A C : Matrix (Fin n) (Fin n) ℝ)
    (r : Matrix (Fin m) (Fin k) ℝ) (h : Matrix (Fin n) (Fin k) ℝ)
    (hi : Xᵀ * X * C = 1) (ha : Xᵀ * Y = A) (hb : Yᵀ * X = A)
    (hr : Y - X * C * A = r * hᵀ) :
    Yᵀ * Y - A * C * A = h * (rᵀ * r) * hᵀ ∧
    trace (C * (Yᵀ * Y)) - trace ((C * A) * (C * A)) =
      trace ((rᵀ * r) * (hᵀ * C * h)) := by
  have hz : Xᵀ * (r * hᵀ) = 0 := by
    rw [← hr, Matrix.mul_sub, ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hi, Matrix.one_mul, sub_self]
  have he : Yᵀ * Y - A * C * A = h * (rᵀ * r) * hᵀ := by
    calc
      _ = Yᵀ * (r * hᵀ) := by
        rw [← hr, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb]
      _ = (Y - X * C * A)ᵀ * (r * hᵀ) := by
        rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.mul_assoc Aᵀ, Matrix.mul_assoc Cᵀ,
          hz, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
      _ = _ := by
        rw [hr, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
  refine ⟨he, ?_⟩
  have ht := congrArg (fun U => trace (C * U)) he
  simp only [Matrix.mul_sub, trace_sub, Matrix.mul_assoc] at ht ⊢
  rw [ht, trace_mul_comm C, Matrix.mul_assoc, trace_mul_comm h]
  simp only [Matrix.mul_assoc]

end PrimeAiryZS05
