import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity

/-!
# Counting pairs after projection to the ordinate axis

Count ordered pairs of different occurrence labels. Distinct heights carry
the product of their horizontal multiplicities. The residual is the ordered
tie count in the convention of Goldston, Lee, Schettler and Suriajaya, §7,
https://arxiv.org/abs/2503.15449.
-/

noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate

/-- Ordered pairs of different occurrence labels split into pairs at unequal
ordinates and the equal-ordinate excess. The unequal-height sum is weighted
by the complete horizontal multiplicities of the two heights, irrespective
of the real parts of their zeros. -/
theorem ordered_distinct_label_pairs_split (T : ℝ) :
    Ncount 0 T * (Ncount 0 T - 1) =
      (∑ t ∈ actualOrdinateSupport T, ∑ u ∈ (actualOrdinateSupport T).erase t,
        actualOrdinateMultiplicity T t * actualOrdinateMultiplicity T u) +
        (actualCollision T - Ncount 0 T) := by
  classical
  let S := actualOrdinateSupport T
  let m := actualOrdinateMultiplicity T
  have hn : ∑ t ∈ S, m t = Ncount 0 T := (actualCount_eq_sum_ordinateMultiplicity T).symm
  have hd : ∑ t ∈ S, (m t) ^ 2 = actualCollision T :=
    (actualCollision_eq_sum_multiplicity_sq T).symm
  have hs : (∑ t ∈ S, ∑ u ∈ S.erase t, m t * m u) + (∑ t ∈ S, (m t) ^ 2) =
      Ncount 0 T * Ncount 0 T := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ t ∈ S, ∑ u ∈ S, m t * m u := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [pow_two]
        exact Finset.sum_erase_add S (fun u => m t * m u) ht
      _ = _ := by simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hn]
  have hrow (n : ℕ) : n * (n - 1) + n = n * n := by
    cases n <;> simp [Nat.succ_eq_add_one, Nat.mul_add] <;> ring
  rw [hd] at hs
  have hN := hrow (Ncount 0 T)
  have hnon := actualCollision_eq_count_add_excess T
  change Ncount 0 T * (Ncount 0 T - 1) =
    (∑ t ∈ S, ∑ u ∈ S.erase t, m t * m u) + (actualCollision T - Ncount 0 T)
  omega

/-- info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.ordered_distinct_label_pairs_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordered_distinct_label_pairs_split

end RiemannResearch.Analysis.ActualZeroCollisionCertificate
