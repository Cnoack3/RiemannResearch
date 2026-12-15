import RiemannResearch.Analysis.MontgomerySampledModularTrace
import RiemannResearch.Analysis.MicroscopicMomentConsequences
import RiemannResearch.Analysis.MontgomeryExceptionalPairs
import RiemannResearch.Analysis.ActualMontgomeryExceptionalPairs
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.FirstHarmonicCounts
import Mathlib.Tactic

/-!
# Modular sampling of the actual forward counts at arbitrary angles

We use the microscopic Cauchy rows of Lamzouri, arXiv:2611.14486, Lemma 2.3,
via the project's unconditional moment theorem. The open left endpoint
deletes the entire tie at the sampled ordinate. No assumption is made on
the fraction of such ties or the proportion of zeros on the line.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs
open FirstHarmonicCounts DyadicZeroWasserstein

theorem clippedOccurrenceCount_sum {T q : ℝ} (ht : 1 < T) (hq : 0 < q) :
    (∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)) / unfoldedCutoff T =
      positiveGapMass T q := by
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have h := positiveGapMass_eq_ordinate_window_counts ht (div_pos hq hl)
  rw [div_mul_cancel₀ _ hl.ne'] at h
  exact h.symm

/-- The row includes all later occurrences up to the clipped upper endpoint. -/
theorem clippedOccurrenceCount_le_row {T q Q : ℝ} (ht : 1 < T) (hq : 0 < q)
    (hu : q ≤ Q) (i : Copies T) :
    (clippedOccurrenceCount T q i : ℝ) ≤
      (1 + (2 * Real.pi * Q)^2) * rowMass Finset.univ (gapWeight T) i := by
  let x := copyOrdinate T i
  let y := min T (x + q / unfoldingScale T)
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have hx : 0 ≤ x := (mem_cutoff.mp i.1.property).2.1.le
  have hxT : x ≤ T := (mem_cutoff.mp i.1.property).2.2
  have hxy : x ≤ y := le_min hxT (le_add_of_nonneg_right (div_pos hq hl).le)
  have hy : y ≤ T := min_le_left _ _
  have hc : (clippedOccurrenceCount T q i : ℝ) =
      (Ncount 0 y : ℝ) - (Ncount 0 x : ℝ) := by
    rw [Ncount_add hx hxy, Nat.cast_add, add_sub_cancel_left]
    rfl
  rw [hc, cumulative_copy_steps hy, cumulative_copy_steps hxT, ← Finset.sum_sub_distrib,
    rowMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hn := mul_nonneg (show 0 ≤ 1 + (2 * Real.pi * Q)^2 by positivity)
    (gapWeight_nonneg T i j)
  by_cases hj : copyOrdinate T j ≤ x
  · simpa only [if_pos hj, if_pos (hj.trans hxy), sub_self] using hn
  rw [if_neg hj, sub_zero]
  split_ifs with hh
  · let d := unfoldingScale T * (copyOrdinate T j - x)
    have hd : 0 ≤ d := mul_nonneg hl.le (sub_nonneg.mpr (le_of_not_ge hj))
    have hb : d ≤ Q := by
      apply le_trans _ hu
      rw [show d = (copyOrdinate T j - x) * unfoldingScale T by unfold d; ring]
      exact (le_div_iff₀ hl).mp (by linarith only [hh.trans (min_le_right _ _)])
    have he : (i.1.1.im - j.1.1.im) * Real.log T = -(2 * Real.pi * d) := by
      dsimp [d, unfoldingScale, x, copyOrdinate]
      field_simp [Real.pi_ne_zero]
      ring
    have hs := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hd)
      (mul_le_mul_of_nonneg_left hb (by positivity)) 2
    rw [gapWeight, he, neg_sq, ← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using add_le_add_left hs 1)
  · exact hn

/-- One height threshold and one constant suffice for all upper endpoints.
The dependence on the endpoint is explicit. -/
theorem clippedOccurrenceCount_uniform (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ Q q : ℝ, 0 < q → q ≤ Q →
      (∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)^k) / unfoldedCutoff T ≤
        (1 + (2 * Real.pi * Q)^2)^k * C := by
  obtain ⟨A,hA,ha⟩ := VerticalDisk.microscopic_rows k hk
  refine ⟨2*A, by positivity, ?_⟩
  have hc : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  filter_upwards [ha, eventually_gt_atTop (1:ℝ),
    hc.eventually_const_lt zero_lt_one, hc.eventually_le_const (by norm_num : (1:ℝ)<2)]
    with T hrow ht hn hu
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  have hn' : 0 < (Ncount 0 T : ℝ) := (div_pos_iff_of_pos_right hd).mp hn
  intro Q q hq hQ
  let B := 1 + (2 * Real.pi * Q)^2
  have hB : 0 ≤ B := by unfold B; positivity
  let R := rowMass Finset.univ (gapWeight T)
  have hsum : (∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)^k) ≤
      B^k * ∑ i : Copies T, R i ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (clippedOccurrenceCount_le_row ht hq hQ i) _
  rw [← Finset.mul_sum, ← div_eq_inv_mul] at hrow
  calc
    _ ≤ (B^k * ∑ i : Copies T, R i ^ k) / unfoldedCutoff T :=
      div_le_div_of_nonneg_right hsum hd.le
    _ = B^k * (((Ncount 0 T : ℝ) / unfoldedCutoff T) *
        ((∑ i : Copies T, R i^k) / (Ncount 0 T : ℝ))) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hrow hn.le).trans (mul_le_mul_of_nonneg_right hu hA))
      (pow_nonneg hB k)

/-- All positive integer moments are bounded simultaneously in the width
on a fixed compact range, with the same normalization as the pair law. -/
theorem clippedOccurrenceCount_moment (Q : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q →
      (∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)^k) / unfoldedCutoff T ≤ C := by
  obtain ⟨C,hC,h⟩ := clippedOccurrenceCount_uniform k hk
  refine ⟨(1 + (2 * Real.pi * Q)^2)^k * C, by positivity, ?_⟩
  filter_upwards [h] with T ht
  exact ht Q

/-- Count units at an arbitrary angle, which may be independent of height. -/
def countHarmonic (T q t : ℝ) : ℝ :=
  (∑ i : Copies T, Real.sin (t * clippedOccurrenceCount T q i) / t) / unfoldedCutoff T

theorem countHarmonic_error (Q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q → ∀ t : ℝ, 0 < t →
      0 ≤ positiveGapMass T q - countHarmonic T q t ∧
      positiveGapMass T q - countHarmonic T q t ≤ C*t^2 := by
  obtain ⟨C,hC,h⟩ := clippedOccurrenceCount_moment Q 3 (by norm_num)
  refine ⟨C/6, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with T hu ht
  intro q hq hQ t hp
  have hd : 0 < unfoldedCutoff T :=
    div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  rw [← clippedOccurrenceCount_sum ht hq, countHarmonic, ← sub_div, ← Finset.sum_sub_distrib]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ =>
    row_sub_sin_nonneg hp (Nat.cast_nonneg _)) hd.le, ?_⟩
  calc
    _ ≤ (t^2 / 6 * ∑ i : Copies T, (clippedOccurrenceCount T q i : ℝ)^3) /
        unfoldedCutoff T := by
      apply div_le_div_of_nonneg_right _ hd.le
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => row_sub_sin_le_cube hp (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (hu q hq hQ) (by positivity : 0 ≤ t^2 / 6)).trans_eq
        (by ring)

theorem occurrenceFirstHarmonic_quartic (Q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ Q →
      0 ≤ positiveGapMass T q - occurrenceFirstHarmonic T q ∧
      positiveGapMass T q - occurrenceFirstHarmonic T q ≤ C / ((Ncount 0 T : ℝ)+1)^4 := by
  obtain ⟨C,hC,h⟩ := countHarmonic_error Q
  refine ⟨C*(2*Real.pi)^2, by positivity, ?_⟩
  filter_upwards [h] with T hu
  intro q hq hQ
  have he : occurrenceAngle T = 2 * Real.pi / ((Ncount 0 T : ℝ)+1)^2 := by
    simp [occurrenceAngle, occurrenceModulus]
  have ha : 0 < occurrenceAngle T := by rw [he]; positivity
  obtain ⟨hl,hr⟩ := hu q hq hQ _ ha
  refine ⟨hl,hr.trans_eq ?_⟩
  rw [he,div_pow,← pow_mul,← mul_div_assoc]

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.occurrenceFirstHarmonic_quartic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occurrenceFirstHarmonic_quartic

end RiemannResearch.Analysis.MontgomeryPositiveGap
