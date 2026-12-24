/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # Finite weighted trace for the Gaussian excess problem

For a diagonal weight with square root Y, put A = Xᵀ X and B = Xᵀ Y Yᵀ X.
Rows of X may repeat. This is a finite identity, with no assertion
about the limit of the residual for arithmetic data.
-/

namespace PrimeAiryZS05
open Matrix

/-- The quadratic trial cost is a sum of squares, even for nonsymmetric C.
The weight factor Y can be rectangular. -/
theorem weighted_residual_trace {m n p : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin p) ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    trace (Yᵀ * Y) - 2 * trace (Cᵀ * ((Xᵀ * Y) * (Xᵀ * Y)ᵀ)) +
      trace (Cᵀ * (Xᵀ * X) * C * ((Xᵀ * Y) * (Xᵀ * Y)ᵀ)) =
      ∑ j, ∑ i, ((Y - X * C * (Xᵀ * Y)) i j) ^ 2 := by
  let Z := X * C * (Xᵀ * Y)
  have hcross : trace (Zᵀ * Y) = trace (Cᵀ * ((Xᵀ * Y) * (Xᵀ * Y)ᵀ)) := by
    unfold Z
    rw [transpose_mul, Matrix.mul_assoc, trace_mul_comm]
    simp only [transpose_mul, Matrix.mul_assoc]
  have hrev : trace (Yᵀ * Z) = trace (Zᵀ * Y) := by
    rw [← trace_transpose (Yᵀ * Z), transpose_mul, transpose_transpose]
  have hquad : trace (Zᵀ * Z) =
      trace (Cᵀ * (Xᵀ * X) * C * ((Xᵀ * Y) * (Xᵀ * Y)ᵀ)) := by
    unfold Z
    rw [transpose_mul, Matrix.mul_assoc, trace_mul_comm]
    simp only [transpose_mul, Matrix.mul_assoc]
  have hs : trace ((Y - Z)ᵀ * (Y - Z)) = ∑ j, ∑ i, ((Y - Z) i j) ^ 2 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, pow_two]
  change _ = ∑ j, ∑ i, ((Y - Z) i j) ^ 2
  rw [← hs, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, hrev, hcross, hquad]
  ring

end PrimeAiryZS05
