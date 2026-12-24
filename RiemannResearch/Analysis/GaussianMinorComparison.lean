/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Common multipliers in Gaussian Hankel comparisons

The index type enumerates the minors in a Cauchy--Binet expansion.
The unweighted coefficients include the squared Vandermonde factor.
The expansions themselves and any estimate forcing vanishing are separate.
-/

namespace PrimeAiryZS05

/-- Bounds for a common row multiplier on every minor, allowing zero minors. -/
theorem minor_sandwich {ι : Type*} {n : ℕ} {a : ι → ℝ} {w : ι → Fin n → ℝ}
    {A D l : ℝ} (hl : 0 ≤ l) (ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i j, l ≤ w i j) (hu : ∀ i j, w i j ≤ 1)
    (hA : HasSum a A) (hD : HasSum (fun i => a i * ∏ j, w i j) D) :
    l ^ n * A ≤ D ∧ D ≤ A := by
  constructor
  · refine hasSum_le ?_ (hA.mul_left (l ^ n)) hD
    intro i
    have hp : (∏ _j : Fin n, l) ≤ ∏ j, w i j :=
      Finset.prod_le_prod (fun _ _ => hl) (fun j _ => hw i j)
    change l ^ n * a i ≤ a i * ∏ j, w i j
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using hp) (ha i)
  · refine hasSum_le ?_ hD hA
    intro i
    have hp : (∏ j, w i j) ≤ ∏ _j : Fin n, (1 : ℝ) :=
      Finset.prod_le_prod (fun j _ => hl.trans (hw i j)) (fun j _ => hu i j)
    exact mul_le_of_le_one_right (ha i) (by simpa using hp)

/-- An ordered change of multipliers preserves a lower comparison of minors. -/
theorem ordered_minor_transfer {ι : Type*} {n : ℕ} {a b : ι → ℝ}
    {w v : ι → Fin n → ℝ} {A B c : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, c * a i ≤ b i)
    (hw : ∀ i j, 0 ≤ w i j) (hv : ∀ i j, w i j ≤ v i j)
    (hA : HasSum (fun i => a i * ∏ j, w i j) A)
    (hB : HasSum (fun i => b i * ∏ j, v i j) B) :
    c * A ≤ B := by
  refine hasSum_le ?_ (hA.mul_left c) hB
  intro i
  change c * (a i * ∏ j, w i j) ≤ b i * ∏ j, v i j
  rw [← mul_assoc]
  exact mul_le_mul (hc i)
    (Finset.prod_le_prod (fun j _ => hw i j) (fun j _ => hv i j))
    (Finset.prod_nonneg fun j _ => hw i j) (hb i)

end PrimeAiryZS05
