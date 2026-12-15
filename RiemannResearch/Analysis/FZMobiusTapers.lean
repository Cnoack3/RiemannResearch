import RiemannResearch.NumberTheory.PrimeNumberTheorem.LogarithmicMobiusMean
import RiemannResearch.NumberTheory.PrimeNumberTheorem.CoprimeMobiusLogDecay
import Mathlib.Tactic

/-!
# The two logarithmic Möbius sums before prime exclusions

See equation (11) in RH/FZPhaseSelberg.md. Use the repository's proved
PNT estimates for the unrestricted means and exact finite Abel summation.
-/

noncomputable section
open Filter
open scoped Real Topology
namespace RiemannResearch.Analysis.FZInterval
open RiemannResearch.NumberTheory.PrimeNumberTheorem
open RiemannResearch.NumberTheory.PrimeNumberTheorem.FixedPrimeCylinder

def muWeighted (B : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ Finset.range n, coefficient B (j + 1) / ((j + 1 : ℕ) : ℝ) * f (j + 1)

def muTaper (B : Finset ℕ) (n : ℕ) (X : ℝ) :=
  muWeighted B n (fun j => Real.log X - Real.log j)

def muTaperLog (B : Finset ℕ) (n : ℕ) (X : ℝ) :=
  muWeighted B n (fun j => Real.log j * (Real.log X - Real.log j))

theorem muWeighted_log (n : ℕ) :
    muWeighted ∅ n (fun j => Real.log j) = logarithmicMobiusMean n := by
  let f := fun j : ℕ => (ArithmeticFunction.moebius j : ℝ) * Real.log j / (j : ℝ)
  have he : (∑ j ∈ Finset.range n, f (j + 1)) = ∑ j ∈ Finset.Icc 1 n, f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  refine Eq.trans ?_ he
  unfold muWeighted
  apply Finset.sum_congr rfl
  intro j _
  simp only [f, coefficient, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, if_true]
  ring

theorem muTaper_empty (n : ℕ) (X : ℝ) :
    muTaper ∅ n X = roughReciprocal ∅ n * Real.log X - logarithmicMobiusMean n := by
  rw [← muWeighted_log]
  simp only [muTaper, roughReciprocal, muWeighted, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul]

theorem muTaperLog_step (n : ℕ) (X : ℝ) :
    muTaperLog ∅ (n + 1) X = muTaperLog ∅ n (n + 1 : ℕ) +
      logarithmicMobiusMean (n + 1) * (Real.log X - Real.log (n + 1 : ℕ)) := by
  rw [← muWeighted_log]
  simp only [muTaperLog, muWeighted, Finset.sum_range_succ, add_mul, Finset.sum_mul]
  rw [add_left_comm, ← add_assoc]
  congr 1
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · ring

theorem muTaperLog_empty_bound {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, |logarithmicMobiusMean n| ≤ C) (n : ℕ) (X : ℝ)
    (hx : 1 ≤ X) (hn : (n : ℝ) ≤ X) :
    |muTaperLog ∅ n X| ≤ C * Real.log X := by
  induction n generalizing X with
  | zero => simpa [muTaperLog, muWeighted] using mul_nonneg hc (Real.log_nonneg hx)
  | succ n ih =>
    have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hl := Real.log_le_log (zero_lt_one.trans_le h1) hn
    have ht := ih _ h1 (by exact_mod_cast Nat.le_succ n)
    rw [muTaperLog_step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (add_le_add ht (mul_le_mul_of_nonneg_right (h (n + 1))
      (sub_nonneg.mpr hl))).trans_eq (by ring)

theorem base_tapers :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (X : ℝ), 1 ≤ X → (n : ℝ) ≤ X → X < n + 1 →
      |muTaper ∅ n X| ≤ C ∧ |muTaperLog ∅ n X| ≤ C * Real.log X := by
  obtain ⟨D, hd, hD⟩ := roughReciprocal_log_product_bound
  have ht := logarithmicMobiusMean_tendsto_neg_one.abs
  rw [← Nat.cofinite_eq_atTop] at ht
  obtain ⟨K, hk⟩ := ht.bddAbove_range_of_cofinite
  let C := D + |K|
  have hc : 0 ≤ C := by unfold C; positivity
  have hm (n : ℕ) : |logarithmicMobiusMean n| ≤ |K| :=
    (hk (Set.mem_range_self n)).trans (le_abs_self K)
  refine ⟨C, hc, ?_⟩
  intro n X hx hn hn'
  refine ⟨?_, muTaperLog_empty_bound hc (fun j => (hm j).trans
    (le_add_of_nonneg_left hd)) n X hx hn⟩
  have hu : |roughReciprocal ∅ n| * roughLogWeight n ≤ D := by
    simpa using hD ∅ (by simp) n
  have hl : Real.log X ≤ roughLogWeight n := by
    unfold roughLogWeight
    linarith [Real.log_le_log (zero_lt_one.trans_le hx) hn'.le]
  rw [muTaper_empty]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.log_nonneg hx)]
  exact add_le_add ((mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans hu) (hm n)

#print axioms base_tapers

end RiemannResearch.Analysis.FZInterval
