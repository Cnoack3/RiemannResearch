import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # Deleting sites in a signed determinant average

For a fixed (possibly dependent) random subset of sites, translate the
test over a measured family. A budget on each site's total exposure
charges only the missing rank. No separation or conditioning bound enters.
-/

noncomputable section
open Finset MeasureTheory
namespace RiemannResearch.Analysis.VandermondeParity
variable {κ : Type*}

theorem prod_cost (v : κ → ℝ) (hv : ∀ j, |v j| = 1) (s : Finset κ) :
    |(∏ j ∈ s, v j) - 1| ≤ ∑ j ∈ s, |v j - 1| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha,
      show v a * (∏ j ∈ s, v j) - 1 =
        (v a - 1) + v a * ((∏ j ∈ s, v j) - 1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, hv, one_mul]
    exact add_le_add le_rfl ih

open scoped Classical in
/-- Pointwise cost with no integral or average interchanged. -/
theorem pointwise_cost {u d : Finset κ} (hd : d ⊆ u) (v : κ → ℝ) (hv : ∀ j, |v j| = 1) :
    |(∏ j ∈ u, v j) - ∏ j ∈ d, v j| ≤ ∑ j ∈ u \ d, |v j - 1| := by
  rw [← prod_sdiff hd, ← sub_one_mul, abs_mul,
    show |∏ j ∈ d, v j| = 1 by simp [Finset.abs_prod, hv], mul_one]
  exact prod_cost v hv _

/-- All translations use the same random subset. The probability of each
deletion is independent of the test position. -/
theorem averaged_cost {α : Type*} {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (u : Finset κ) (a : Finset α) (d : α → Finset κ) (p : α → ℝ) (r : ℕ)
    (hp : ∀ x ∈ a, 0 ≤ p x) (hm : ∑ x ∈ a, p x = 1)
    (hd : ∀ x ∈ a, p x ≠ 0 → d x ⊆ u ∧ (d x).card = r)
    (w : Y → κ → ℝ) (hw : ∀ i j, |w i j| = 1)
    (hi : ∀ j, Integrable (fun i => |w i j - 1|) μ)
    {c : ℝ} (hc : ∀ j, (∫ i, |w i j - 1| ∂μ) ≤ c) :
    (∫ i, |(∏ j ∈ u, w i j) - ∑ x ∈ a, p x * ∏ j ∈ d x, w i j| ∂μ) ≤
      ((u.card - r : ℕ) : ℝ) * c := by
  classical
  let b (x : α) (i : Y) := ∑ j ∈ u \ d x, |w i j - 1|
  have hib (x : α) : Integrable (b x) μ := integrable_finsetSum _ fun j _ => hi j
  calc
    _ ≤ ∫ i, ∑ x ∈ a, p x * b x i ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (integrable_finsetSum _ fun x _ => (hib x).const_mul (p x)) (ae_of_all _ fun i => ?_)
      have he : (∏ j ∈ u, w i j) - ∑ x ∈ a, p x * ∏ j ∈ d x, w i j =
          ∑ x ∈ a, p x * ((∏ j ∈ u, w i j) - ∏ j ∈ d x, w i j) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hm, one_mul]
      dsimp only
      rw [he]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul, abs_of_nonneg (hp x hx)]
      by_cases hz : p x = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (pointwise_cost (hd x hx hz).1 _ (hw i)) (hp x hx)
    _ ≤ ∑ x ∈ a, p x * (((u.card - r : ℕ) : ℝ) * c) := by
      rw [integral_finsetSum _ fun x _ => (hib x).const_mul (p x)]
      refine sum_le_sum fun x hx => ?_
      rw [integral_const_mul]
      by_cases hz : p x = 0
      · simp [hz]
      obtain ⟨hsub, he⟩ := hd x hx hz
      apply mul_le_mul_of_nonneg_left _ (hp x hx)
      unfold b
      rw [integral_finsetSum _ fun j _ => hi j]
      apply (sum_le_sum (s := u \ d x) fun j _ => hc j).trans
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hsub, he]
    _ = _ := by rw [← sum_mul, hm, one_mul]

end RiemannResearch.Analysis.VandermondeParity
