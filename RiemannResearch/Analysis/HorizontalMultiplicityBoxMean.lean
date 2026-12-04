/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SignedContourBoxCoefficients
import RiemannResearch.Analysis.CriticalBandFourierPairs
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.ActualFirstGapMarginal

/-!
# Horizontal multiplicity and the distinct unit-window mean

An ordinate of total multiplicity `m` supplies `m` occurrence labels. Keeping a
single label at that height loses `m - 1`, while its ordered collision excess is
`m * (m - 1)`. HMH controls the latter, including ties between different zeros
at the same height. Under HMH a central strip of any eventually nonnegative
width has distinct unit-window intensity one. The signed factorial comparisons
remain explicit hypotheses of the critical-line box Laplace criterion.
-/

noncomputable section

open Filter Set MeasureTheory Asymptotics Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualDistinctWindowDensity

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open TranslatedZeroWindow PrimeCountingWindow MontgomeryPositiveGap
open WeightedFactorialTest DysonFourPoint

/-- Counting every height once costs at most half the ordered collision excess.
The gap count on the left is exactly the total number of redundant copies. -/
theorem twice_zeroInteriorGapCount_le_occurrenceExcess (T : ℝ) :
    2 * zeroInteriorGapCount T ≤ occurrenceExcess (copyOrdinate T) := by
  classical
  have hfiber (n : ℕ) : 2 * n ≤ 2 + n * (n - 1) := by
    by_cases hn : 2 ≤ n
    · have h := Nat.mul_le_mul_right (n - 1) hn
      omega
    · interval_cases n <;> decide
  have hsum := Finset.sum_le_sum (s := actualOrdinateSupport T)
    (fun τ _ => hfiber (actualOrdinateMultiplicity T τ))
  rw [← Finset.mul_sum, ← actualCount_eq_sum_ordinateMultiplicity,
    Finset.sum_add_distrib] at hsum
  rw [occurrenceExcess_eq_multiplicityExcess, multiplicityExcess]
  change 2 * zeroInteriorGapCount T ≤
    ∑ τ ∈ actualOrdinateSupport T, actualOrdinateMultiplicity T τ *
      (actualOrdinateMultiplicity T τ - 1)
  have hcard := zeroInteriorGapCount_add_support T
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
  omega

/-- Eventually every retained unfolded height contributes one unit of start
length. The same threshold works for every mask of occurrence labels. -/
theorem eventually_retained_distinct_unitMean_eq_card {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) :
    ∀ᶠ T : ℝ in atTop, ∀ K : Finset (Copies T),
      centerMean (factorialBoxLength T) (windowCount (factorialUnfolding T)
        (primeBandHeights A T K) 0 1) =
      ((K.image (copyOrdinate T)).card : ℝ) / factorialBoxLength T := by
  classical
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((1 / A) * (2 * Real.pi))] with T ht hlog
  intro K
  have hpi : 0 < 2 * Real.pi := by positivity
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos ht) hpi
  have ha : 1 / A ≤ unfoldingScale T := (le_div_iff₀ hpi).mpr hlog
  have h1 : 1 ≤ unfoldingScale T * A := (div_le_iff₀ hA).mp ha
  have hend : unfoldingScale T * T = factorialBoxLength T := by
    unfold unfoldingScale factorialBoxLength
    ring
  rw [primeBandHeights_eq hA hb, translatedWindow_count_exact]
  apply congrArg (fun n : ℝ => n / factorialBoxLength T)
  calc
    _ = ∑ _y ∈ K.image (copyOrdinate T), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
      have hlo : 1 ≤ factorialUnfolding T (copyOrdinate T c) :=
        h1.trans (mul_le_mul_of_nonneg_left (width_below_copies hb le_rfl c) hs.le)
      have hhi : factorialUnfolding T (copyOrdinate T c) ≤ factorialBoxLength T :=
        (mul_le_mul_of_nonneg_left (mem_cutoff.mp c.1.2).2.2 hs.le).trans hend.le
      rw [sub_zero, inter_eq_left.mpr (Icc_subset_Icc (sub_nonneg.mpr hlo) hhi),
        Real.volume_real_Icc]
      rw [show factorialUnfolding T (copyOrdinate T c) -
        (factorialUnfolding T (copyOrdinate T c) - 1) = 1 by ring, max_eq_left zero_le_one]
    _ = _ := by simp

/-- HMH supplies distinct unit intensity for every eventually nonnegative
scaled central-strip width, including the identically zero width. -/
theorem retained_distinct_unitMean_of_hmh {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (width : ℝ → ℝ) (hw : ∀ᶠ T : ℝ in atTop, 0 ≤ width T)
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    Tendsto (fun T => centerMean (factorialBoxLength T) (windowCount (factorialUnfolding T)
      (primeBandHeights A T (centralStrip T (width T))) 0 1)) atTop (𝓝 1) := by
  have hd := CriticalBandFourierPairs.central_strip_height_density_of_hmh width hw
    (horizontalMultiplicity_iff_excess_ratio.mp hm)
  have h := hd.mul tendsto_count_div_mainTerm
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_count_pos, eventually_retained_distinct_unitMean_eq_card hA hb]
    with T hN heq
  rw [heq (centralStrip T (width T))]
  change ((((centralStrip T (width T)).image (copyOrdinate T)).card : ℝ) / (Ncount 0 T : ℝ)) *
    ((Ncount 0 T : ℝ) / factorialBoxLength T) =
    (((centralStrip T (width T)).image (copyOrdinate T)).card : ℝ) / factorialBoxLength T
  rw [← mul_div_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne']

/-- With HMH the signed-contour criterion only needs the factorial comparison
for the chosen box test and sine-model parameters. -/
theorem density_and_critical_laplace_of_hmh_and_retained_contour {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅)
    {m : ℕ} (B : DisjointBoxTest m) (η : ProbabilityMeasure ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
      ~[atTop] (fun T => (Ncount 0 T : ℝ)))
    (hmatch : ∀ k, Tendsto (fun T => retainedContourCoefficient .distinctOrdinates A T
      (wideInghamPairBand T (commonFactorialMargin T)) B k) atTop
      (𝓝 (Q^k / k.factorial * windowMean η k))) :
    DensityLimits (fun T => wideInghamPairBand T (commonFactorialMargin T)) factorialBoxLength ∧
    Tendsto (fun T => boxMean (factorialUnfolding T) T (factorialBoxLength T) (lineLabels T)
      B.left B.right (boxLaplaceTest B.level)) atTop (𝓝 (windowSeries η Q)) := by
  apply density_and_critical_laplace_of_retained_contour hA hb B η Q hQ _ hmatch
  apply retained_distinct_unitMean_of_hmh hA hb
    (fun T => Real.log T * (inghamVoidBandEdge T (commonFactorialMargin T) - 1/2)) _ hm
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hL
  have hp : 0 ≤ Real.log T := zero_le_one.trans hL
  have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hL
  unfold inghamVoidBandEdge commonFactorialMargin
  apply mul_nonneg hp
  linarith [div_nonneg
    (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) hll)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (sq_nonneg (Real.log (Real.log T))))) hp]

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.twice_zeroInteriorGapCount_le_occurrenceExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twice_zeroInteriorGapCount_le_occurrenceExcess

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.eventually_retained_distinct_unitMean_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_retained_distinct_unitMean_eq_card

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.retained_distinct_unitMean_of_hmh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retained_distinct_unitMean_of_hmh

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.density_and_critical_laplace_of_hmh_and_retained_contour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_and_critical_laplace_of_hmh_and_retained_contour

end RiemannResearch.Analysis.ActualDistinctWindowDensity
