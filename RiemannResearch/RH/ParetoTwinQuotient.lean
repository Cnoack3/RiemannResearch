import Lean.Util.CollectAxioms
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Finite sets of labels in a closed prime span

A continuous finite-coordinate subtraction commutes with passage to
the closed span. The quotient after deleting a finite set of indices
remembers exactly the primes among those indices.
-/

noncomputable section
namespace RiemannResearch.RH.ParetoTwinQuotient

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def primeSpan (g : ℕ → H) : Submodule ℝ H :=
  (Submodule.span ℝ (g '' {p : ℕ | p.Prime})).topologicalClosure

def remaining (g : ℕ → H) (s : Finset ℕ) : Submodule ℝ H :=
  (Submodule.span ℝ (g '' {p : ℕ | p.Prime ∧ p ∉ s})).topologicalClosure

/-- The remaining closed span, considered inside the original prime span. -/
def deleted (g : ℕ → H) (s : Finset ℕ) : Submodule ℝ (primeSpan g) :=
  (remaining g s).comap (primeSpan g).subtype

theorem prime_mem (g : ℕ → H) {p : ℕ} (hp : p.Prime) : g p ∈ primeSpan g :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, hp, rfl⟩)

theorem remaining_le (g : ℕ → H) (s : Finset ℕ) : remaining g s ≤ primeSpan g := by
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨p, hp, rfl⟩
  exact prime_mem g hp.1

def labelMap (g : ℕ → H) (C : ℕ → H →L[ℝ] ℝ) (s : Finset ℕ) :
    primeSpan g →ₗ[ℝ] (↥(s.filter Nat.Prime) → ℝ) where
  toFun x i := C i.val x.val
  map_add' x y := by funext i; exact map_add (C i.val) x.val y.val
  map_smul' a x := by funext i; exact map_smul (C i.val) a x.val

variable (g : ℕ → H) (C : ℕ → H →L[ℝ] ℝ)
variable (hdual : ∀ i, 1 < i → ∀ p : ℕ, p.Prime → C i (g p) = if i = p then 1 else 0)

private def eraseMap (s : Finset ℕ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H -
    ∑ i : s.filter Nat.Prime, (C i.val).smulRight (g i.val)

private theorem eraseMap_apply (s : Finset ℕ) (x : H) :
    eraseMap g C s x =
      x - ∑ i : s.filter Nat.Prime, C i.val x • g i.val := by
  simp [eraseMap]

private theorem label_prime {s : Finset ℕ} (i : s.filter Nat.Prime) : i.val.Prime :=
  (Finset.mem_filter.mp i.property).2

include hdual

theorem labelMap_surjective (s : Finset ℕ) :
    Function.Surjective (labelMap g C s) := by
  intro y
  have hmem : (∑ j : s.filter Nat.Prime, y j • g j.val) ∈ primeSpan g :=
    Submodule.sum_mem _ fun j _ => (primeSpan g).smul_mem _ (prime_mem g (label_prime j))
  refine ⟨⟨_, hmem⟩, ?_⟩
  funext i
  change C i.val (∑ j : s.filter Nat.Prime, y j • g j.val) = y i
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, hdual _ (label_prime i).one_lt _ (label_prime i), if_pos rfl,
      smul_eq_mul, mul_one]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun e => hji (Subtype.ext e.symm)
    rw [map_smul, hdual _ (label_prime i).one_lt _ (label_prime j), if_neg hne, smul_zero]
  · simp

private theorem eraseMap_mem (s : Finset ℕ) (x : primeSpan g) :
    eraseMap g C s x.val ∈ remaining g s := by
  have hc : IsClosed (remaining g s : Set H) := Submodule.isClosed_topologicalClosure _
  have hsub : primeSpan g ≤ (remaining g s).comap (eraseMap g C s).toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ (hc.preimage (eraseMap g C s).continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    change Nat.Prime p at hp
    change eraseMap g C s (g p) ∈ remaining g s
    rw [eraseMap_apply]
    by_cases hin : p ∈ s
    · let j : s.filter Nat.Prime := ⟨p, Finset.mem_filter.mpr ⟨hin, hp⟩⟩
      rw [Finset.sum_eq_single j]
      · change g p - C p (g p) • g p ∈ remaining g s
        rw [hdual p hp.one_lt p hp, if_pos rfl, one_smul, sub_self]
        exact (remaining g s).zero_mem
      · intro i _ hij
        have hne : i.val ≠ p := fun e => hij (Subtype.ext e)
        rw [hdual _ (label_prime i).one_lt _ hp, if_neg hne, zero_smul]
      · simp
    · have hz (i : s.filter Nat.Prime) : C i.val (g p) • g i.val = 0 := by
        have hne : i.val ≠ p := fun e => hin (e ▸ (Finset.mem_filter.mp i.property).1)
        rw [hdual _ (label_prime i).one_lt _ hp, if_neg hne, zero_smul]
      rw [Finset.sum_eq_zero (fun i _ => hz i), sub_zero]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, ⟨hp, hin⟩, rfl⟩)
  exact hsub x.property

theorem labelMap_ker (s : Finset ℕ) : (labelMap g C s).ker = deleted g s := by
  ext x
  rw [LinearMap.mem_ker]
  change labelMap g C s x = 0 ↔ x.val ∈ remaining g s
  constructor
  · intro hx
    have hm := eraseMap_mem g C hdual s x
    have hz (i : s.filter Nat.Prime) : C i.val x.val • g i.val = 0 := by
      have he : C i.val x.val = 0 := congrFun hx i
      rw [he, zero_smul]
    rwa [eraseMap_apply, Finset.sum_eq_zero (fun i _ => hz i), sub_zero] at hm
  · intro hx
    funext i
    have hsub : remaining g s ≤ (C i.val).ker := by
      apply Submodule.topologicalClosure_minimal _ _ (C i.val).isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨p, hp, rfl⟩
      change Nat.Prime p ∧ p ∉ s at hp
      have hne : i.val ≠ p := fun e => hp.2 (e ▸ (Finset.mem_filter.mp i.property).1)
      change C i.val (g p) = 0
      rw [hdual _ (label_prime i).one_lt _ hp.1, if_neg hne]
    exact hsub hx

theorem deletion_finrank (s : Finset ℕ) :
    Module.finrank ℝ ((primeSpan g) ⧸ deleted g s) = (s.filter Nat.Prime).card := by
  rw [← labelMap_ker g C hdual s,
    ((labelMap g C s).quotKerEquivOfSurjective (labelMap_surjective g C hdual s)).finrank_eq,
    Module.finrank_pi, Fintype.card_coe]

theorem pair_finrank (n : ℕ) :
    Module.finrank ℝ ((primeSpan g) ⧸ deleted g {n, n + 2}) =
      (({n, n + 2} : Finset ℕ).filter Nat.Prime).card :=
  deletion_finrank g C hdual _

end RiemannResearch.RH.ParetoTwinQuotient
end

run_cmd do
  for decl in [``RiemannResearch.RH.ParetoTwinQuotient.prime_mem,
      ``RiemannResearch.RH.ParetoTwinQuotient.remaining_le,
      ``RiemannResearch.RH.ParetoTwinQuotient.labelMap_surjective,
      ``RiemannResearch.RH.ParetoTwinQuotient.labelMap_ker,
      ``RiemannResearch.RH.ParetoTwinQuotient.deletion_finrank,
      ``RiemannResearch.RH.ParetoTwinQuotient.pair_finrank] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        throwError "Unexpected transitive axiom for {decl}: {axiomName}"
