import RiemannResearch.Analysis.PrimeGramFactorialScan

/-! # Consecutive short-gap counts from strict pairs and inclusive triples -/
noncomputable section
open Finset
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

/-- Occurrence indices are distinct even when their physical heights coincide. -/
def strictIndexPairs {n : ℕ} (x : Fin n → ℝ) (q : ℝ) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter fun z ↦ z.1 < z.2 ∧ 0 < x z.2 - x z.1 ∧ x z.2-x z.1 ≤ q

def consecutiveIndexPairs {n : ℕ} (x : Fin n → ℝ) (q : ℝ) :=
  (strictIndexPairs x q).filter fun z ↦ z.2.val = z.1.val+1

def inclusiveIndexTriples {n : ℕ} (x : Fin n → ℝ) (q : ℝ) : Finset (Fin n × Fin n × Fin n) := by
  classical
  exact univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ x t.2.2-x t.1 ≤ q

/-- Send a nonconsecutive pair (i,j) to (i,i+1,j). For sorted occurrences
this bounds the difference between the strict and consecutive statistics.
The triple comparison retains every repeated height among the three labels. -/
theorem nonconsecutive_pairs_le_triples {n : ℕ} (x : Fin n → ℝ) (q : ℝ) :
    (strictIndexPairs x q).card ≤ (consecutiveIndexPairs x q).card + (inclusiveIndexTriples x q).card := by
  classical
  let A := strictIndexPairs x q
  let B := consecutiveIndexPairs x q
  have hsub : B ⊆ A := Finset.filter_subset _ _
  have hcount : (A \ B).card ≤ (inclusiveIndexTriples x q).card := by
    apply Finset.card_le_card_of_injOn (fun z : Fin n × Fin n ↦
      (z.1, (if h : z.1.val+1 < n then ⟨z.1.val+1,h⟩ else z.1), z.2))
    · intro z hz
      obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨_,hij,_,hq⟩ := Finset.mem_filter.mp ha
      have hne : z.2.val ≠ z.1.val+1 := fun he ↦ hn (Finset.mem_filter.mpr ⟨ha,he⟩)
      have hij' : z.1.val < z.2.val := hij
      have hstep : z.1.val+1 < z.2.val := by omega
      have hn' := hstep.trans z.2.isLt
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [dif_pos hn']
      exact ⟨show z.1.val < z.1.val+1 by omega,hstep,hq⟩
    · intro z _ w _ h
      have hfst := congrArg (fun t : Fin n × Fin n × Fin n ↦ t.1) h
      have hlst := congrArg (fun t : Fin n × Fin n × Fin n ↦ t.2.2) h
      exact Prod.ext hfst hlst
  rw [Finset.card_sdiff_of_subset hsub] at hcount
  change A.card ≤ B.card + _
  omega

end RiemannResearch.Analysis.PrimeGramCurvature
