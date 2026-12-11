import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Multiplicative marks on finite selection weights

Source: user-provided argument for higher-rank empty selections. The only
minor properties needed here are positivity, the singleton identity and
Hadamard's product bound. No independence of the labels is assumed.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Probability.FiniteSelection

variable {ι : Type*} [DecidableEq ι]

private theorem product_increment (s : Finset ι) (d b : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 1 ≤ b i) :
    (∏ i ∈ s, (b i * d i + 1)) - (∏ i ∈ s, (d i + 1)) ≤
      Real.exp (∑ i ∈ s, b i * d i) * ∑ i ∈ s, (b i - 1) * d i := by
  have hm (i) : 0 ≤ b i * d i := mul_nonneg (zero_le_one.trans (hb i)) (hd i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Finset.sum_insert hi, Real.exp_add]
    have hp : (∏ j ∈ s, (d j + 1)) ≤ Real.exp (∑ j ∈ s, b j * d j) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod (fun j _ => add_nonneg (hd j) zero_le_one) fun j _ => ?_
      exact (add_le_add (le_mul_of_one_le_left (hd j) (hb j)) le_rfl).trans
        (Real.add_one_le_exp _)
    have h1 : 1 ≤ Real.exp (b i * d i) := (le_add_of_nonneg_left (hm i)).trans (Real.add_one_le_exp _)
    have h2 := mul_le_mul_of_nonneg_left ih (add_nonneg (hm i) zero_le_one)
    have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b i * d i))
      (mul_nonneg (Real.exp_pos (∑ j ∈ s, b j * d j)).le
        (show 0 ≤ ∑ j ∈ s, (b j - 1) * d j from
          Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (hb j)) (hd j)))
    have h4 := mul_le_mul_of_nonneg_left
      (hp.trans (le_mul_of_one_le_left (Real.exp_pos _).le h1))
      (mul_nonneg (sub_nonneg.mpr (hb i)) (hd i))
    linarith only [h2, h3, h4]

variable [Fintype ι]

/-- The normalizer and its increment under multiplicative marks. The
lower bound keeps all singletons. The upper bound compares each increment
to the same increment for independent product weights. -/
theorem marked_weight_bounds (w : Finset ι → ℝ) (d b : ι → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 1 ≤ b i)
    (h1 : ∀ i, w {i} = d i) (hp : ∀ s, w s ≤ ∏ i ∈ s, d i) :
    let Z := ∑ s : Finset ι, (∏ i ∈ s, b i) * w s
    let D := ∑ i, (b i - 1) * d i
    let E := Real.exp (∑ i, b i * d i)
    Z ≤ E ∧ D ≤ Z - ∑ s, w s ∧ Z - ∑ s, w s ≤ E * D := by
  dsimp only
  have he (f : ι → ℝ) : (∏ i, (f i + 1)) = ∑ s : Finset ι, ∏ i ∈ s, f i := by
    rw [Finset.prod_add_one]
    have hu : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
    rw [hu]
  have hb0 (s : Finset ι) : 1 ≤ ∏ i ∈ s, b i := Finset.one_le_prod (fun i _ => hb i)
  constructor
  · calc
      _ ≤ ∑ s : Finset ι, ∏ i ∈ s, b i * d i := by
        apply Finset.sum_le_sum
        intro s _
        rw [Finset.prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (hp s) (zero_le_one.trans (hb0 s))
      _ = ∏ i, (b i * d i + 1) := (he fun i => b i * d i).symm
      _ ≤ _ := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod
          (fun i _ => add_nonneg (mul_nonneg (zero_le_one.trans (hb i)) (hd i)) zero_le_one)
          (fun i _ => Real.add_one_le_exp _)
  rw [← Finset.sum_sub_distrib]
  constructor
  · let f (s : Finset ι) := (∏ i ∈ s, b i) * w s - w s
    calc
      _ = ∑ s ∈ Finset.univ.image (fun i : ι => ({i} : Finset ι)), f s := by
        rw [Finset.sum_image (by intro i _ j _ h; simpa using h)]
        simp only [f, Finset.prod_singleton, h1, sub_mul, one_mul]
      _ ≤ ∑ s, f s := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun s _ _ => sub_nonneg.mpr (le_mul_of_one_le_left (hw s) (hb0 s)))
  · refine le_trans ?_ (product_increment Finset.univ d b hd hb)
    rw [he, he, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro s _
    rw [Finset.prod_mul_distrib]
    simpa only [sub_mul, one_mul] using
      mul_le_mul_of_nonneg_left (hp s) (sub_nonneg.mpr (hb0 s))

end RiemannResearch.Probability.FiniteSelection
