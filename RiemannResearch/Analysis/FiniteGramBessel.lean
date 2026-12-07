import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite Bessel estimate from absolute Gram row sums

The proof is the symmetric Schur estimate applied to the exact squared norm
of a finite real linear combination.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.FiniteGramBessel

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem synthesis_norm_sq_le (v : ι → E) (C : ℝ)
    (hrow : ∀ i, ∑ j, |inner ℝ (v i) (v j)| ≤ C) (a : ι → ℝ) :
    ‖∑ i, a i • v i‖ ^ 2 ≤ C * ∑ i, (a i) ^ 2 := by
  classical
  let G (i j : ι) := |inner ℝ (v i) (v j)|
  have hG (i j : ι) : G i j = G j i := congrArg abs (real_inner_comm _ _)
  have hterm (i j : ι) :
      a i * (a j * inner ℝ (v i) (v j)) ≤ ((a i) ^ 2 + (a j) ^ 2) / 2 * G i j := by
    calc
      _ ≤ |a i * (a j * inner ℝ (v i) (v j))| := le_abs_self _
      _ = (|a i| * |a j|) * G i j := by simp only [abs_mul, G, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        nlinarith only [sq_nonneg (|a i|-|a j|), sq_abs (a i), sq_abs (a j)]
  have hs : (∑ i, ∑ j, (a j) ^ 2 * G i j) = ∑ i, ∑ j, (a i) ^ 2 * G i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hG]
  calc
    _ = ∑ i, ∑ j, a i * (a j * inner ℝ (v i) (v j)) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [real_inner_comm (v j) (v i)]
    _ ≤ ∑ i, ∑ j, ((a i) ^ 2 + (a j) ^ 2) / 2 * G i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i, (a i) ^ 2 * ∑ j, G i j := by
      simp_rw [show ∀ i j, ((a i) ^ 2 + (a j) ^ 2) / 2 * G i j =
        ((a i) ^ 2 * G i j + (a j) ^ 2 * G i j) / 2 from fun _ _ => by ring]
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum, hs]
      ring
    _ ≤ ∑ i, (a i) ^ 2 * C := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

theorem bessel_of_gram_rows (v : ι → E) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, |inner ℝ (v i) (v j)| ≤ C) (w : E) :
    (∑ i, (inner ℝ w (v i)) ^ 2) ≤ C * ‖w‖ ^ 2 := by
  let a (i : ι) := inner ℝ w (v i)
  let y := ∑ i, a i • v i
  let S := ∑ i, (a i) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : inner ℝ w y = S := by simp only [y, S, a, inner_sum, real_inner_smul_right, pow_two]
  have hcs : S ≤ ‖w‖ * ‖y‖ := by rw [← he]; exact real_inner_le_norm w y
  have hsq := mul_self_le_mul_self hS hcs
  have hy : ‖y‖ ^ 2 ≤ C * S := synthesis_norm_sq_le v C hrow a
  change S ≤ C * ‖w‖ ^ 2
  by_cases hz : S = 0
  · rw [hz]
    exact mul_nonneg hC (sq_nonneg _)
  · apply (le_of_mul_le_mul_right _ (lt_of_le_of_ne hS (Ne.symm hz)))
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hy (sq_nonneg ‖w‖)]

end RiemannResearch.Analysis.FiniteGramBessel
