import RiemannResearch.Analysis.DyadicPrimeGapHorizontalLimit
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import RiemannResearch.Analysis.OccurrenceCollisionMultiplicity

/-! # The horizontal jump and equal-height pairs

At zero unfolded gap, the signed horizontal jump averaged over actual labels is
the sum of squared height multiplicities divided by the size of the dyadic block.
The elementary Fejér integral bounds this quantity at every positive bandwidth.
It does not evaluate the horizontal increment on an interval of nonzero length.

For the ordinate Fourier identity and the distinction between a complex zero
and an occupied height, see Goldston and Suriajaya, arXiv:2511.20059, §§3–4.
The nonnegative Fourier identity here uses the existing finite-sample theorem. -/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicPrimeGapZeroMode
open ActualZeroOrdinate ZeroOrdinate OrdinateCollisionCertificate

/-- The ordinate of an actual occurrence rank in the dyadic block. -/
def blockRankHeight (T : ℝ) (i : ↥(ranks T)) : ℝ := cutoffOrdinate (2 * T) i.val

private theorem origin_weight {T : ℝ} (ht : 2 * Real.pi < T) (i j : ℕ) :
    weight T 0 0 i j =
      if cutoffOrdinate (2 * T) i = cutoffOrdinate (2 * T) j then 1 else 0 := by
  have hp := scale_pos ht
  unfold weight
  split_ifs with h k k
  · rfl
  · have hz := le_antisymm h.2 h.1
    have hd := (mul_eq_zero.mp hz).resolve_left hp.ne'
    exact (k (sub_eq_zero.mp hd).symm).elim
  · have he : scale T * (cutoffOrdinate (2 * T) j - cutoffOrdinate (2 * T) i) = 0 := by
      rw [k, sub_self, mul_zero]
    exact (h ⟨he.ge, he.le⟩).elim
  · rfl

private theorem collision_eq_full {T : ℝ} (ht : 2 * Real.pi < T) :
    (occurrenceCollision (blockRankHeight T) : ℝ) =
      ∑ i ∈ ranks T, ∑ j ∈ ranks T, weight T 0 0 i j := by
  classical
  have lift (f : ℕ → ℝ) : (∑ i : ↥(ranks T), f i.val) = ∑ i ∈ ranks T, f i :=
    Finset.sum_attach _ _
  unfold occurrenceCollision
  simp only [Nat.cast_sum]
  calc
    _ = ∑ i : ↥(ranks T), ∑ j : ↥(ranks T), weight T 0 0 i.val j.val := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [origin_weight ht]
      by_cases h : blockRankHeight T i = blockRankHeight T j
      · have h' : cutoffOrdinate (2 * T) i.val = cutoffOrdinate (2 * T) j.val := h
        simp only [if_pos h, if_pos h', Nat.cast_one]
      · have h' : cutoffOrdinate (2 * T) i.val ≠ cutoffOrdinate (2 * T) j.val := h
        simp only [if_neg h, if_neg h', Nat.cast_zero]
    _ = ∑ i : ↥(ranks T), ∑ j ∈ ranks T, weight T 0 0 i.val j :=
      Finset.sum_congr rfl fun i _ => lift (weight T 0 0 i.val)
    _ = _ := lift (fun i : ℕ => ∑ j ∈ ranks T, weight T 0 0 i j)

private theorem full_eq_erased_add (T : ℝ) :
    (∑ i ∈ ranks T, ∑ j ∈ ranks T, weight T 0 0 i j) =
      (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, weight T 0 0 i j) +
        ((ranks T).card : ℝ) := by
  calc
    _ = ∑ i ∈ ranks T, ((∑ j ∈ (ranks T).erase i, weight T 0 0 i j) + 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := (Finset.sum_erase_add (ranks T) (weight T 0 0 i) hi).symm
      simpa only [show weight T 0 0 i i = 1 by simp [weight]] using h
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The contour jump includes every ordered pair on the same horizontal line. -/
theorem horizontalJump_eq_collision {T : ℝ} (ht : 2 * Real.pi < T)
    (hne : (signedRanks T).Nonempty) :
    horizontalMean T 0 0 =
      (occurrenceCollision (blockRankHeight T) : ℝ) / ((ranks T).card : ℝ) := by
  have hr : (ranks T).Nonempty := signedRanks_eq T ▸ hne
  have hn : ((ranks T).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hr).ne'
  have hs := actual_zeroMode_edge_split (l := 0) (r := 0) ht le_rfl hne
  have h0 : smoothEdgeMean T 0 0 = 0 := by simp [smoothEdgeMean, anchorMean]
  have h1 : selfWeight 0 0 = 1 := by simp [selfWeight]
  rw [h0, add_zero, h1] at hs
  rw [collision_eq_full ht, full_eq_erased_add, add_div, div_self hn]
  change horizontalMean T 0 0 = actualIntervalMean T 0 0 + 1
  linarith only [hs]

/-- At a fixed ordinate all distinct complex zeros and analytic copies are combined
before squaring. This formula includes the fixed self-label contribution. -/
theorem horizontalJump_eq_height_squares {T : ℝ} (ht : 2 * Real.pi < T)
    (hne : (signedRanks T).Nonempty) :
    horizontalMean T 0 0 =
      ((∑ τ ∈ ordinateSupport (blockRankHeight T),
        (ordinateMultiplicity (blockRankHeight T) τ) ^ 2 : ℕ) : ℝ) / ((ranks T).card : ℝ) := by
  rw [horizontalJump_eq_collision ht hne, occurrenceCollision_eq_sum_multiplicity_sq]

/-- The finite triangular Fourier integral gives an upper bound for the signed jump.
This holds at any positive bandwidth and uses real ordinates only. -/
theorem horizontalJump_le_triangularEnergy {T R : ℝ} (ht : 2 * Real.pi < T)
    (hne : (signedRanks T).Nonempty) (hR : 0 < R) :
    horizontalMean T 0 0 ≤ triangularBandEnergy (blockRankHeight T) R / ((ranks T).card : ℝ) := by
  rw [horizontalJump_eq_collision ht hne, triangularBandEnergy_eq_sincEnergy _ hR]
  exact div_le_div_of_nonneg_right (collision_le_sincEnergy _ _) (Nat.cast_nonneg _)

/-- info: 'RiemannResearch.Analysis.DyadicPrimeGapZeroMode.horizontalJump_eq_height_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizontalJump_eq_height_squares

/-- info: 'RiemannResearch.Analysis.DyadicPrimeGapZeroMode.horizontalJump_le_triangularEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms horizontalJump_le_triangularEnergy

end RiemannResearch.Analysis.DyadicPrimeGapZeroMode
