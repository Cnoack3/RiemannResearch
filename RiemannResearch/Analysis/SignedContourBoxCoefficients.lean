/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.WideInghamBoxFactorialLocalization
import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.SignedPrimeDistinctHeightPairs
import RiemannResearch.Analysis.ActualZeroCountNormalization

/-!
# Retained factorial box coefficients from the signed prime contour

The right-continuous signed prefix decodes occurrence ranks. For occurrence
counts we subtract the exact exterior-copy count. For distinct counts we
intersect the decoded height support with the image of the retained labels.
The horizontal mask is supplied separately. The signed representation leaves
the microscopic arithmetic comparisons and the distinct unit-window mean open.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ActualDistinctWindowDensity
open ActualZeroOrdinate TranslatedZeroWindow WeightedFactorialTest
open PrimeCountingWindow MontgomeryPositiveGap DysonFourPoint

private theorem decoded_occurrence_count {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (T : ℝ) (u : ℝ → ℝ) (a b z : ℝ) :
    (windowLabels (fun j => u (primeLabelHeight A T j))
      (Finset.range ⌊primePrefix A T⌋₊) a b z).card =
      (windowLabels (position u T) Finset.univ a b z).card := by
  classical
  let f (y : ℝ) : ℕ := if z ∈ Icc (u y-b) (u y-a) then 1 else 0
  rw [primePrefix_eq_count hA hb, Nat.floor_natCast]
  simp only [windowLabels, Finset.card_filter]
  change ∑ j ∈ Finset.range (Ncount 0 T), f (primeLabelHeight A T j) =
    ∑ c : Copies T, f (copyOrdinate T c)
  rw [← cutoffOrdinate_sum T f]
  apply Finset.sum_congr rfl
  intro j hj
  rw [primeLabelHeight_eq_cutoffOrdinate hA hb (Finset.mem_range.mp hj)]

open scoped Classical in
/-- Each signed rank carries one analytic occurrence. Losing some of a tied
fiber subtracts only the exterior labels from that fiber. Distinct heights
are counted after the retained support is formed. -/
def retainedContourCount (P : BoxPopulation) (A T : ℝ) (K : Finset (Copies T)) (a b z : ℝ) : ℕ :=
  match P with
  | .occurrences =>
    (windowLabels (fun j => factorialUnfolding T (primeLabelHeight A T j))
      (Finset.range ⌊primePrefix A T⌋₊) a b z).card -
    (windowLabels (position (factorialUnfolding T) T) (Finset.univ \ K) a b z).card
  | .distinctOrdinates => (windowLabels (factorialUnfolding T) (primeBandHeights A T K) a b z).card

theorem retainedContourCount_occurrences {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (T : ℝ) (K : Finset (Copies T)) (a b z : ℝ) :
    retainedContourCount .occurrences A T K a b z =
      (windowLabels (position (factorialUnfolding T) T) K a b z).card := by
  classical
  rw [retainedContourCount, decoded_occurrence_count hA hb, windowLabels_sdiff]
  have h := Finset.card_sdiff_add_card_eq_card
    (windowLabels_mono (position (factorialUnfolding T) T) (Finset.subset_univ K) a b z)
  omega

def retainedContourCoefficient {m : ℕ} (P : BoxPopulation) (A T : ℝ) (K : Finset (Copies T))
    (B : DisjointBoxTest m) (k : ℕ) : ℝ :=
  ∫ z, coefficient (boxMarks B.level (fun i =>
    retainedContourCount P A T K (B.left i) (B.right i) z)) k
    ∂boxCenterMeasure (factorialBoxLength T)

/-- Exact at every center before averaging, for every finite mask and every order. -/
theorem retainedContourCoefficient_eq_actual {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {m : ℕ} (P : BoxPopulation) (T : ℝ) (K : Finset (Copies T)) (B : DisjointBoxTest m) (k : ℕ) :
    retainedContourCoefficient P A T K B k = actualBoxCoefficient P T K B k := by
  cases P with
  | occurrences => simp only [retainedContourCoefficient, retainedContourCount_occurrences hA hb,
      actualBoxCoefficient, boxCoefficientMean]
  | distinctOrdinates =>
    simp only [retainedContourCoefficient, retainedContourCount, primeBandHeights_eq hA hb,
      actualBoxCoefficient, boxCoefficientMean]

private theorem cubic_identity (l : List ℝ) :
    6 * coefficient l 3 = l.sum^3 - 3*l.sum*(l.map (fun w => w^2)).sum +
      2*(l.map (fun w => w^3)).sum := by
  induction l with
  | nil => norm_num [coefficient]
  | cons w l ih =>
    have h := twice_second_coefficient l
    rw [coefficient_one_eq_sum] at h
    change 6*(coefficient l 3 + w*coefficient l 2) = (w+l.sum)^3 -
      3*(w+l.sum)*(w^2+(l.map (fun x => x^2)).sum) + 2*(w^3+(l.map (fun x => x^3)).sum)
    linear_combination ih + 3*w*h

private theorem boxMarks_power_sum {m : ℕ} (t : Fin m → ℝ) (n : Fin m → ℕ) (j : ℕ) :
    ((boxMarks t n).map (fun w => w^j)).sum = ∑ i, (n i : ℝ)*(1-Real.exp (-(t i)))^j := by
  simp [boxMarks, boxLevels, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    List.sum_replicate, nsmul_eq_mul, Function.comp_def]

/-- Cubic evaluation directly in signed box counts. The diagonal corrections
retain the distinction between occurrence ranks and distinct ordinates. -/
theorem retainedContour_third_coefficient {m : ℕ} (P : BoxPopulation) (A T : ℝ)
    (K : Finset (Copies T)) (B : DisjointBoxTest m) :
    retainedContourCoefficient P A T K B 3 =
      ∫ z, let S (j : ℕ) := ∑ i, (retainedContourCount P A T K (B.left i) (B.right i) z : ℝ) *
              (1-Real.exp (-(B.level i)))^j
           ((S 1)^3 - 3*S 1*S 2 + 2*S 3)/6 ∂boxCenterMeasure (factorialBoxLength T) := by
  apply integral_congr_ae
  filter_upwards with z
  let n (i : Fin m) := retainedContourCount P A T K (B.left i) (B.right i) z
  have h := cubic_identity (boxMarks B.level n)
  have h1 := boxMarks_power_sum B.level n 1
  simp [pow_one] at h1
  rw [h1, boxMarks_power_sum, boxMarks_power_sum] at h
  apply (eq_div_iff (by norm_num : (6:ℝ) ≠ 0)).mpr
  rw [mul_comm 6 (coefficient (boxMarks B.level n) 3)] at h
  simpa only [n, pow_one] using h

/-- For each target value, the full comparison is equivalent to its
signed-contour comparison in the one common shrinking band. -/
theorem full_factorial_limit_iff_retained_contour {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {m : ℕ} (B : DisjointBoxTest m) (P : BoxPopulation) (k : ℕ) (v : ℝ) :
    Tendsto (fun T => actualBoxCoefficient P T Finset.univ B k) atTop (𝓝 v) ↔
    Tendsto (fun T => retainedContourCoefficient P A T
      (wideInghamPairBand T (commonFactorialMargin T)) B k) atTop (𝓝 v) := by
  simp_rw [retainedContourCoefficient_eq_actual hA hb]
  have h := commonInghamBand_factorial_loss_tendsto B P k
  constructor
  · intro hf
    simpa only [sub_sub_cancel,sub_zero] using hf.sub h
  · intro hr
    simpa only [sub_add_cancel,zero_add] using h.add hr

private theorem distinct_coefficient_eq_representatives {m : ℕ} (T : ℝ) (K : Finset (Copies T))
    (B : DisjointBoxTest m) (k : ℕ) :
    actualBoxCoefficient .distinctOrdinates T K B k =
    ∫ z, coefficient (boxMarks B.level (boxCounts (factorialUnfolding T) T (representatives T K)
      B.left B.right z)) k ∂boxCenterMeasure (factorialBoxLength T) := by
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (fun n => coefficient (boxMarks B.level n) k)
  funext i
  have h := windowCount_representatives_eq_distinct (factorialUnfolding T) T K
    (B.left i) (B.right i) z
  simp only [windowCount_eq_card] at h
  exact_mod_cast h.symm

/-- The two arithmetic inputs are distinct unit intensity and the retained
distinct factorial comparisons to the sine determinant at every fixed order. -/
theorem density_and_critical_laplace_of_retained_contour {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    {m : ℕ} (B : DisjointBoxTest m) (η : ProbabilityMeasure ℝ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hu : Tendsto (fun T => centerMean (factorialBoxLength T) (windowCount (factorialUnfolding T)
      (primeBandHeights A T (wideInghamPairBand T (commonFactorialMargin T))) 0 1)) atTop (𝓝 1))
    (hmatch : ∀ k, Tendsto (fun T => retainedContourCoefficient .distinctOrdinates A T
      (wideInghamPairBand T (commonFactorialMargin T)) B k) atTop
      (𝓝 (Q^k / k.factorial * windowMean η k))) :
    DensityLimits (fun T => wideInghamPairBand T (commonFactorialMargin T)) factorialBoxLength ∧
    Tendsto (fun T => boxMean (factorialUnfolding T) T (factorialBoxLength T) (lineLabels T)
      B.left B.right (boxLaplaceTest B.level)) atTop (𝓝 (windowSeries η Q)) := by
  have hv : ∀ᶠ T : ℝ in atTop, 0 < factorialBoxLength T := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    exact div_pos (mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)) (by positivity)
  refine density_and_critical_laplace_with_unfolding _ factorialUnfolding factorialBoxLength hv
    tendsto_count_div_mainTerm ?_ B.left B.right B.level B.lower_le_upper B.left_ge_lower
    B.right_le_upper B.nonnegative η Q hQ ?_
  · apply hu.congr'
    filter_upwards with T
    rw [primeBandHeights_eq hA hb]
    apply congrArg (centerMean (factorialBoxLength T))
    funext z
    exact (windowCount_representatives_eq_distinct (factorialUnfolding T) T _ 0 1 z).symm
  · intro k
    simpa only [retainedContourCoefficient_eq_actual hA hb, distinct_coefficient_eq_representatives]
      using hmatch k

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.retainedContourCoefficient_eq_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedContourCoefficient_eq_actual

/--
info: 'RiemannResearch.Analysis.ActualDistinctWindowDensity.density_and_critical_laplace_of_retained_contour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_and_critical_laplace_of_retained_contour

end RiemannResearch.Analysis.ActualDistinctWindowDensity
