import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RiemannResearch.Analysis.RootedCutoffComparison

/-- Exact signed cutoff, weight change and normalization terms for a finite sum. -/
theorem signed_cutoff_partition {ι : Type*} (s : Finset ι)
    (old : ι → Prop) [DecidablePred old] (wT wS : ι → ℝ)
    (NS NT : ℝ) (hNS : NS ≠ 0) (hNT : NT ≠ 0) :
    NT * ((∑ i ∈ s, wT i) / NT -
      (∑ i ∈ s.filter old, wS i) / NS) =
      (∑ i ∈ s.filter (fun i => ¬ old i), wT i) +
        ((∑ i ∈ s.filter old, wT i) - (∑ i ∈ s.filter old, wS i)) -
        (NT - NS) * ((∑ i ∈ s.filter old, wS i) / NS) := by
  have hpartition :
      (∑ i ∈ s.filter old, wT i) +
          (∑ i ∈ s.filter (fun i => ¬ old i), wT i) =
        ∑ i ∈ s, wT i := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : old i <;> simp [h]
  rw [← hpartition]
  field_simp [hNS, hNT] <;> ring

/--
info: 'RiemannResearch.Analysis.RootedCutoffComparison.signed_cutoff_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms signed_cutoff_partition

end RiemannResearch.Analysis.RootedCutoffComparison
