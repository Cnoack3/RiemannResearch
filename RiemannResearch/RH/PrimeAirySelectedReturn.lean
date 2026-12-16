/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryGrid
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# A single selected return for the prime Airy grid

The Critical Line, finite Brownian passage. In the setting of the independent
increments and composition in Dauvergne, Ortmann and Virág, arXiv:1812.00309,
Definition 10.1, the event selecting the first failed constraint is independent
of that site's return. This is an extra input beyond the marginal laws.
Only this event-level independence is needed. No independence within either
slice is used. The estimate also applies before taking the Brownian limit.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def firstMiss (X : Ω → ℕ → ℝ) (j : ℕ) : Set Ω :=
  {ω | 0 < X ω j ∧ ∀ i < j, X ω i ≤ 0}

theorem firstMiss_mass (X : Ω → ℕ → ℝ) (n : ℕ)
    (hm : ∀ j ≤ n, Measurable (fun ω => X ω j)) :
    ∑ j ∈ Finset.range (n+1), μ.real (firstMiss X j) =
      1 - μ.real {ω | ∀ j ≤ n, X ω j ≤ 0} := by
  classical
  let I := Finset.range (n+1)
  have md (j : ℕ) (hj : j ∈ I) : MeasurableSet (firstMiss X j) := by
    have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp only [firstMiss, Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_lt measurable_const (hm j hjn)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
        measurableSet_le (hm i (by omega)) measurable_const)
  have dis : (I : Set ℕ).PairwiseDisjoint (firstMiss X) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.1.not_ge (hj.2 i h)
    · exact hj.1.not_ge (hi.2 j h)
  have he : (⋃ j ∈ I, firstMiss X j) = {ω | ∀ j ≤ n, X ω j ≤ 0}ᶜ := by
    ext ω
    rw [mem_iUnion₂, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨j,hj,h⟩ ha
      exact h.1.not_ge (ha j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    · intro h
      push Not at h
      refine ⟨Nat.find h, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_spec h).1),
        (Nat.find_spec h).2, ?_⟩
      intro i hi
      exact le_of_not_gt fun hg => Nat.find_min h hi ⟨by have := (Nat.find_spec h).1; omega, hg⟩
  have mm : MeasurableSet {ω | ∀ j ≤ n, X ω j ≤ 0} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      measurableSet_le (hm j hj) measurable_const
  rw [← measureReal_biUnion_finset dis md, he, measureReal_compl mm, probReal_univ]

/-- Actual first-miss probabilities weight the return tails. -/
theorem selected_return (X B : Ω → ℕ → ℝ) (Y : Ω → ℝ) (n : ℕ) (a b : ℝ)
    (ind : ∀ j ≤ n, IndepSet (firstMiss X j) {ω | B ω j ≤ -a} μ)
    (comp : ∀ ω, ∀ j ≤ n, X ω j + B ω j ≤ Y ω + b) :
    μ.real {ω | Y ω ≤ -(b+a)} ≤ μ.real {ω | ∀ j ≤ n, X ω j ≤ 0} +
      ∑ j ∈ Finset.range (n+1), μ.real (firstMiss X j) * μ.real {ω | B ω j ≤ -a} := by
  classical
  let D := fun j => firstMiss X j ∩ {ω | B ω j ≤ -a}
  have sub : {ω | Y ω ≤ -(b+a)} ⊆ {ω | ∀ j ≤ n, X ω j ≤ 0} ∪
      ⋃ j ∈ Finset.range (n+1), D j := by
    intro ω hω
    change Y ω ≤ -(b+a) at hω
    by_cases h : ∀ j ≤ n, X ω j ≤ 0
    · exact Or.inl h
    push Not at h
    have hj := (Nat.find_spec h).1
    have hp := (Nat.find_spec h).2
    refine Or.inr (mem_iUnion₂.mpr ⟨Nat.find h, Finset.mem_range.mpr
      (Nat.lt_succ_of_le hj), ⟨hp, ?_⟩, ?_⟩)
    · intro i hi
      exact le_of_not_gt fun hg => Nat.find_min h hi ⟨by omega, hg⟩
    · change B ω (Nat.find h) ≤ -a
      linarith only [comp ω _ hj, hp, hω]
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_biUnion_finset_le _ D).trans ?_)))
  apply Finset.sum_le_sum
  intro j hj
  have hi := (ind j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).measure_inter_eq_mul
  unfold D Measure.real
  rw [hi, ENNReal.toReal_mul]

/-- The cost of returning from one failed site, with no grid cardinality loss. -/
theorem selected_return_uniform (X B : Ω → ℕ → ℝ) (Y : Ω → ℝ) (n : ℕ) (a b q : ℝ)
    (hm : ∀ j ≤ n, Measurable (fun ω => X ω j))
    (ind : ∀ j ≤ n, IndepSet (firstMiss X j) {ω | B ω j ≤ -a} μ)
    (comp : ∀ ω, ∀ j ≤ n, X ω j + B ω j ≤ Y ω + b)
    (hq : ∀ j ≤ n, μ.real {ω | B ω j ≤ -a} ≤ q) :
    μ.real {ω | Y ω ≤ -(b+a)} ≤ μ.real {ω | ∀ j ≤ n, X ω j ≤ 0} +
      (1 - μ.real {ω | ∀ j ≤ n, X ω j ≤ 0}) * q := by
  refine (selected_return μ X B Y n a b ind comp).trans ?_
  apply add_le_add le_rfl
  rw [← firstMiss_mass μ X n hm, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (hq j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) measureReal_nonneg

/-- A selected return for the repository's exact prime barrier. -/
theorem selected_prime_grid (A : Ω → ℝ → ℝ) (s n : ℕ) (B : Ω → ℕ → ℝ)
    (Y : Ω → ℝ) (a q : ℝ)
    (hm : ∀ x, Measurable (fun ω => A ω x))
    (ind : ∀ j ≤ n, IndepSet (firstMiss (fun ω => score s n (A ω)) j)
      {ω | B ω j ≤ -a} μ)
    (comp : ∀ ω, ∀ j ≤ n, A ω ((j : ℝ) / n) - ((j : ℝ) / n)^2 + B ω j ≤ Y ω)
    (hq : ∀ j ≤ n, μ.real {ω | B ω j ≤ -a} ≤ q) :
    μ.real {ω | Y ω ≤ -(barrier s n + a)} ≤
      cdf μ A s n 0 + (1 - cdf μ A s n 0) * q := by
  have he : cdf μ A s n 0 = μ.real {ω | ∀ j ≤ n, score s n (A ω) j ≤ 0} := by
    unfold cdf
    congr 1
    ext ω
    change grid s n (A ω) ≤ 0 ↔ ∀ j ≤ n, score s n (A ω) j ≤ 0
    constructor
    · intro h j hj
      exact (le_grid s n (A ω) hj).trans h
    · intro h
      apply (Finset.sup'_le_iff _ _).mpr
      intro j hj
      exact h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [he]
  refine selected_return_uniform μ (fun ω => score s n (A ω)) B Y n a (barrier s n) q
    ?_ ind ?_ hq
  · intro j _
    exact ((hm _).sub measurable_const).add measurable_const
  · intro ω j hj
    have hh : height s j / Real.sqrt n ≤ barrier s n :=
      Finset.le_sup' (fun i => height s i / Real.sqrt n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    unfold score
    linarith only [comp ω j hj, hh]

/-- Across a set of switch sites with individual mass w and inverse
temperature a, a common lower bound costs the log of the entire tube mass. -/
theorem tube_glue {ι : Type*} (S : Finset ι) (F G : ι → ℝ)
    {a w x y z : ℝ} (ha : 0 < a) (hw : 0 < w) (hs : S.Nonempty)
    (hf : ∀ i ∈ S, x ≤ F i) (hg : ∀ i ∈ S, y ≤ G i)
    (hz : w * ∑ i ∈ S, Real.exp (a * (F i + G i)) ≤ Real.exp (a * z)) :
    x + y + Real.log (w * S.card) / a ≤ z := by
  have hm : 0 < w * (S.card : ℝ) :=
    mul_pos hw (Nat.cast_pos.mpr (Finset.card_pos.mpr hs))
  have hl : w * S.card * Real.exp (a * (x+y)) ≤ Real.exp (a * z) := by
    refine le_trans ?_ hz
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hw.le
    calc
      _ = ∑ _i ∈ S, Real.exp (a * (x+y)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add (hf i hi) (hg i hi)) ha.le)
  have h := Real.log_le_log (mul_pos hm (Real.exp_pos _)) hl
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ ha]
  linarith

end RiemannResearch.RH.Burnol.PrimeAiryGrid
