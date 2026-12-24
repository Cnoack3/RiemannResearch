/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GaussianWeightedTrace
import Mathlib.Tactic.Ring

/-! # Finite ridge residual for the Gaussian excess problem

Only the displayed right inverse and symmetry are used. No separation of
rows or convergence of arithmetic moments is asserted here.
-/

namespace PrimeAiryZS05
open Matrix

/-- Remove the ridge from the middle of the quadratic term. -/
theorem ridge_square {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (hC : (A + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) * C = 1) :
    C * A * C = C - ε • (C * C) := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hC
  have h : A * C = 1 - ε • C := eq_sub_of_add_eq hC
  rw [Matrix.mul_assoc, h, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]

/-- Exact residual after ridge substitution, allowing repeated rows. -/
theorem ridge_residual_trace {m n p : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin p) ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (hs : Cᵀ = C) (hC : (Xᵀ * X + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) * C = 1) :
    trace (Yᵀ * Y) - trace ((C + ε • (C * C)) * ((Xᵀ * Y) * (Xᵀ * Y)ᵀ)) =
      ∑ j, ∑ i, ((Y - X * C * (Xᵀ * Y)) i j) ^ 2 := by
  rw [← weighted_residual_trace X Y C, hs, ridge_square (Xᵀ * X) C ε hC,
    Matrix.add_mul, Matrix.sub_mul, trace_add, trace_sub]
  ring

end PrimeAiryZS05
