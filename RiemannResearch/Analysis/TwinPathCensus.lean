import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms
import Lean.Elab.Tactic.Omega

/-!
# Finite path census for the signed prime-pair energy estimate

Mixed TP-02, paper-2103. Paths are counted by occurrence. No prime correlation or CRT estimate is assumed to hold for the actual primes.
-/
open scoped BigOperators
namespace RiemannResearch.Analysis.TwinPathCensus
variable {ι : Type*}

def windows (s : Finset ι) (L : ι → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ s, (L i + 1 - k)

theorem recover_multiplicity (s : Finset ι) (L : ι → ℕ) (k : ℕ) :
    windows s L k + windows s L (k+2) =
      2 * windows s L (k+1) + ∑ i ∈ s, (if L i = k then 1 else 0) := by
  unfold windows
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  split <;> omega

theorem nonisolated_vertices (s : Finset ι) (L : ι → ℕ) :
    2 * windows s L 2 =
      windows s L 3 + ∑ i ∈ s, (if 2 ≤ L i then L i else 0) := by
  unfold windows
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  split <;> omega

theorem signed_path_cap (s : Finset ι) (L : ι → ℕ) (P E : ι → ℝ)
    (c T B : ℝ) (hc : 0 ≤ c)
    (hP : ∀ i ∈ s, |P i| ≤ c * E i)
    (hE : ∀ i ∈ s, E i ≤ (L i : ℝ) * B)
    (hT : ∑ i ∈ s, E i ≤ T) :
    |∑ i ∈ s, P i| ≤ c * min T ((∑ i ∈ s, (L i : ℝ)) * B) := by
  calc
    _ ≤ ∑ i ∈ s, |P i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, c * E i := Finset.sum_le_sum hP
    _ = c * ∑ i ∈ s, E i := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      refine le_min hT ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hE
end RiemannResearch.Analysis.TwinPathCensus

#print axioms RiemannResearch.Analysis.TwinPathCensus.recover_multiplicity
#print axioms RiemannResearch.Analysis.TwinPathCensus.nonisolated_vertices
#print axioms RiemannResearch.Analysis.TwinPathCensus.signed_path_cap
run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinPathCensus.recover_multiplicity,
      ``RiemannResearch.Analysis.TwinPathCensus.nonisolated_vertices,
      ``RiemannResearch.Analysis.TwinPathCensus.signed_path_cap] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

namespace RiemannResearch.Analysis.TwinPathDeficit
/- Mixed Research Program, paper-1953. -/
theorem weighted_edge_deficit {ι : Type*} (s : Finset ι)
    (a b x y : ι → ℝ) :
    (∑ i ∈ s, (b i ^ 2 * x i ^ 2 + a i ^ 2 * y i ^ 2)) -
      2 * (∑ i ∈ s, a i * b i * (x i * y i)) =
      ∑ i ∈ s, (b i * x i - a i * y i)^2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem signed_path_deficit {ι : Type*} (s : Finset ι)
    (a b x y : ι → ℝ) (c E : ℝ)
    (hdiag : (∑ i ∈ s, (b i ^ 2 * x i ^ 2 + a i ^ 2 * y i ^ 2)) = 2*c*E) :
    c*E - (∑ i ∈ s, a i * b i * (x i * y i)) =
      (1/2) * ∑ i ∈ s, (b i * x i - a i * y i)^2 := by
  rw [← weighted_edge_deficit, hdiag]
  ring
end RiemannResearch.Analysis.TwinPathDeficit

#print axioms RiemannResearch.Analysis.TwinPathDeficit.weighted_edge_deficit
#print axioms RiemannResearch.Analysis.TwinPathDeficit.signed_path_deficit
run_cmd do
  for decl in [``RiemannResearch.Analysis.TwinPathDeficit.weighted_edge_deficit,
      ``RiemannResearch.Analysis.TwinPathDeficit.signed_path_deficit] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"
