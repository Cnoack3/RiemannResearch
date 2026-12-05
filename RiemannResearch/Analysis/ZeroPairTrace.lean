/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SignedPrimeContourGapTrace

/-! # Actual zero pairs in the signed contour

For each occurrence the contour counts the other occurrences in a forward
window with a strict lower endpoint and an inclusive upper endpoint. The
window is clipped at the sampling height. The gamma increment and the signed
Euler edge are retained exactly. Grouping both occurrence sums by distinct
complex roots gives the product of their analytic multiplicities.

The midpoint convention restores half the projected equal-ordinate count.
Consequently its pair statistic is one half of the symmetric closed window,
including every ordered tie. The finite identities use neither simplicity
nor the Riemann hypothesis. The strict positive-gap discrepancy remains
in the requested signed trace with coefficient one.

The counting convention is that of Goldston, Lee, Schettler and Suriajaya,
*Pair correlation conjecture for the zeros of the Riemann zeta-function I*,
https://doi.org/10.1112/mtk.70127, (1.3)–(1.5). The collected count
identity at positive widths also appears in `MontgomerySignedCesaroTrace`.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap PrimeCountingWindow ZeroOrdinate
  ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- The upper endpoint of the forward window at height x. -/
def zeroPairTip (T q x : ℝ) : ℝ := min T (x + q / unfoldingScale T)

/-- A single oriented pair contributes iff its unfolded gap is in (0,q]. -/
def zeroPairStep (T q x y : ℝ) : ℝ :=
  if 0 < unfoldingScale T * (y - x) ∧ unfoldingScale T * (y - x) ≤ q then 1 else 0

@[simp] theorem zeroPairStep_tie (T q x : ℝ) : zeroPairStep T q x x = 0 := by
  simp [zeroPairStep]

private theorem scale_positive {T : ℝ} (hT : 1 < T) : 0 < unfoldingScale T :=
  div_pos (Real.log_pos hT) (by positivity)

private theorem anchor_le_tip {T q x : ℝ} (hT : 1 < T) (hq : 0 ≤ q) (hx : x ≤ T) :
    x ≤ zeroPairTip T q x :=
  le_min hx (le_add_of_nonneg_right (div_nonneg hq (scale_positive hT).le))

/-- Clipping the tip does not change any pair with target at most T. -/
theorem zeroPairStep_eq_clipped {T q x y : ℝ} (hT : 1 < T) (hy : y ≤ T) :
    zeroPairStep T q x y = if x < y ∧ y ≤ zeroPairTip T q x then 1 else 0 := by
  have hl := scale_positive hT
  have he : unfoldingScale T * (y - x) ≤ q ↔ y ≤ zeroPairTip T q x := by
    rw [zeroPairTip, le_min_iff, and_iff_right hy, mul_comm (unfoldingScale T), ← le_div_iff₀ hl]
    constructor <;> intro h <;> linarith only [h]
  simp only [zeroPairStep, mul_pos_iff_of_pos_left hl, sub_pos, he]

/-- A row of the double sum is an exact count, with no good-height hypothesis. -/
theorem zeroPairStep_sum_eq_count {T q x : ℝ} (hT : 1 < T) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hxT : x ≤ T) :
    (∑ j : Copies T, zeroPairStep T q x (copyOrdinate T j)) = (Ncount x (zeroPairTip T q x) : ℝ) := by
  let b := zeroPairTip T q x
  have hxb : x ≤ b := anchor_le_tip hT hq hxT
  have hbT : b ≤ T := min_le_left _ _
  have hN : (Ncount x b : ℝ) = (Ncount 0 b : ℝ) - (Ncount 0 x : ℝ) := by
    rw [Ncount_add hx hxb, Nat.cast_add]
    ring
  change _ = (Ncount x b : ℝ)
  rw [hN, cumulative_copy_steps hbT, cumulative_copy_steps hxT, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hy : copyOrdinate T j ≤ T := (mem_cutoff.mp j.1.property).2.2
  rw [zeroPairStep_eq_clipped hT hy]
  change (if x < copyOrdinate T j ∧ copyOrdinate T j ≤ b then (1 : ℝ) else 0) = _
  by_cases h : copyOrdinate T j ≤ x
  · simp [h, h.trans hxb, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

/-- Exact signed contour value in one row of the zero pair sum. -/
theorem horizontalArgument_eq_zeroPairRow {T q x : ℝ} (hT : 1 < T) (hq : 0 ≤ q)
    (hx : 1 ≤ x) (hxT : x ≤ T) :
    inclusiveHorizontalArgument (zeroPairTip T q x) - inclusiveHorizontalArgument x =
      (∑ j : Copies T, zeroPairStep T q x (copyOrdinate T j)) -
        (∫ u in x..zeroPairTip T q x, Zeta23.mu u) - 2 * (rightLandauLine x (zeroPairTip T q x) 0).re := by
  have hx₀ := zero_le_one.trans hx
  have hxb := anchor_le_tip hT hq hxT
  rw [zeroPairStep_sum_eq_count hT hq hx₀ hxT, ← discrepancy_sub hx₀ hxb,
    discrepancy_sub_eq_horizontal_add_right hx (hx.trans hxb)]
  ring

/-- Regrouping ordered occurrences by distinct roots preserves the product of orders. -/
theorem zeroPairSum_eq_roots (T : ℝ) (f : ℂ → ℂ → ℝ) :
    (∑ i : Copies T, ∑ j : Copies T, f i.1.1 j.1.1) =
      ∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T, (zeroMult ρ : ℝ) * (zeroMult σ : ℝ) * f ρ σ := by
  have he : realSum T (fun ρ => realSum T (f ρ)) = ∑ i : Copies T, ∑ j : Copies T, f i.1.1 j.1.1 := by
    simp only [realSum_eq_copies]
  rw [← he]
  simp only [realSum, Finset.mul_sum, mul_assoc]

theorem positiveGapMass_eq_zeroPairSum (T q : ℝ) :
    positiveGapMass T q = (∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T,
      (zeroMult ρ : ℝ) * (zeroMult σ : ℝ) * zeroPairStep T q ρ.im σ.im) / unfoldedCutoff T :=
  congrArg (fun s : ℝ => s / unfoldedCutoff T)
    (zeroPairSum_eq_roots T (fun ρ σ => zeroPairStep T q ρ.im σ.im))

/-- The sampled argument is the exact strict pair mass minus the sampled gamma term. -/
theorem sampledArgumentIncrement_eq_zeroPairs_sub_gamma {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledArgumentIncrement T q = positiveGapMass T q - sampledHeightIncrement smoothCount T q := by
  let a := copyOrdinate T
  let b := fun i : Copies T => zeroPairTip T q (a i)
  change (∑ i : Copies T, (discrepancy (b i) - discrepancy (a i))) / unfoldedCutoff T =
    (∑ i : Copies T, ∑ j : Copies T, zeroPairStep T q (a i) (a j)) / unfoldedCutoff T -
      (∑ i : Copies T, (smoothCount (b i) - smoothCount (a i))) / unfoldedCutoff T
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hx : 0 ≤ a i := (mem_cutoff.mp i.1.property).2.1.le
  have hxT : a i ≤ T := (mem_cutoff.mp i.1.property).2.2
  have hxb : a i ≤ b i := anchor_le_tip hT hq hxT
  rw [discrepancy_sub hx hxb, smoothCount_sub]
  exact congrArg (fun s : ℝ => s - ∫ u in a i..b i, Zeta23.mu u)
    (zeroPairStep_sum_eq_count hT hq hx hxT).symm

theorem sampledHorizontalArgument_eq_zeroPairs {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledHorizontalArgument T q = positiveGapMass T q - sampledHeightIncrement smoothCount T q -
      2 * sampledRightLandauLine T q := by
  rw [← sampledArgumentIncrement_eq_zeroPairs_sub_gamma hT hq,
    sampledArgumentIncrement_eq_horizontal_add_right hT hq]
  ring

/-- Exact finite split into strict pair discrepancy, sampled gamma drift and prime error. -/
theorem sampledPrimeTrace_eq_zeroPairDiscrepancy {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledArgumentIncrement T q + primeProbeEnergy T q =
      (positiveGapMass T q - sineGapMass q) + (q - sampledHeightIncrement smoothCount T q) +
        primeProbeEnergyExcess T q := by
  rw [sampledArgumentIncrement_eq_zeroPairs_sub_gamma hT hq, primeProbeEnergyExcess]
  ring

/-- Contribution to the symmetric closed window, including zero gap. -/
def closedZeroPairStep (T q x y : ℝ) : ℝ :=
  if |unfoldingScale T * (y - x)| ≤ q then 1 else 0

/-- Half the normalized ordered pair mass on the symmetric closed window. -/
def halfClosedZeroPairMass (T q : ℝ) : ℝ :=
  (∑ i : Copies T, ∑ j : Copies T,
    closedZeroPairStep T q (copyOrdinate T i) (copyOrdinate T j)) / (2 * unfoldedCutoff T)

theorem halfClosedZeroPairMass_eq_roots (T q : ℝ) :
    halfClosedZeroPairMass T q = (∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T,
      (zeroMult ρ : ℝ) * (zeroMult σ : ℝ) * closedZeroPairStep T q ρ.im σ.im) /
        (2 * unfoldedCutoff T) :=
  congrArg (fun s : ℝ => s / (2 * unfoldedCutoff T))
    (zeroPairSum_eq_roots T (fun ρ σ => closedZeroPairStep T q ρ.im σ.im))

private theorem closedZeroPairStep_eq {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) (x y : ℝ) :
    closedZeroPairStep T q x y = zeroPairStep T q x y + zeroPairStep T q y x +
      (if x = y then 1 else 0) := by
  have hl := scale_positive hT
  rcases lt_trichotomy x y with h | rfl | h
  · have hp := mul_pos hl (sub_pos.mpr h)
    have hn := mul_neg_of_pos_of_neg hl (sub_neg.mpr h)
    simp only [closedZeroPairStep, zeroPairStep, abs_of_pos hp, hp, not_lt.mpr hn.le,
      true_and, false_and, h.ne, if_false, add_zero]
  · simp [closedZeroPairStep, hq]
  · have hp := mul_pos hl (sub_pos.mpr h)
    have hn := mul_neg_of_pos_of_neg hl (sub_neg.mpr h)
    have he : -(unfoldingScale T * (y - x)) = unfoldingScale T * (x - y) := by ring
    simp only [closedZeroPairStep, zeroPairStep, abs_of_neg hn, hp, not_lt.mpr hn.le, he,
      true_and, false_and, h.ne', if_false, zero_add, add_zero]

/-- The two signs give equal mass. Ties contribute in full to the symmetric
window before division by two. -/
theorem halfClosedZeroPairMass_eq {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    halfClosedZeroPairMass T q = positiveGapMass T q +
      (actualCollision T : ℝ) / (2 * unfoldedCutoff T) := by
  classical
  let a := copyOrdinate T
  have hc : (∑ i : Copies T, ∑ j : Copies T, if a i = a j then (1 : ℝ) else 0) =
      (actualCollision T : ℝ) := by
    simp only [actualCollision, occurrenceCollision, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, a]
  have hf : (∑ i : Copies T, ∑ j : Copies T, zeroPairStep T q (a j) (a i)) =
      ∑ j : Copies T, ∑ i : Copies T, zeroPairStep T q (a j) (a i) := Finset.sum_comm
  change (∑ i : Copies T, ∑ j : Copies T, closedZeroPairStep T q (a i) (a j)) /
      (2 * unfoldedCutoff T) =
    (∑ i : Copies T, ∑ j : Copies T, zeroPairStep T q (a i) (a j)) / unfoldedCutoff T + _
  simp only [closedZeroPairStep_eq hT hq, Finset.sum_add_distrib]
  rw [hc, hf]
  simp only [← div_div]
  ring

/-- The midpoint contour sees the symmetric closed pair window. -/
theorem sampledMidpointHorizontalArgument_eq_closedZeroPairs {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledMidpointHorizontalArgument T q = halfClosedZeroPairMass T q -
      sampledHeightIncrement smoothCount T q - 2 * sampledRightLandauLine T q := by
  rw [sampledMidpointHorizontalArgument_eq, sampledHorizontalArgument_eq_zeroPairs hT hq,
    halfClosedZeroPairMass_eq hT hq]
  ring

/-- Removing the distinct-label ties from the midpoint preserves the diagonal. -/
theorem correctedMidpointHorizontalArgument_eq_zeroPairs {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    correctedMidpointHorizontalArgument T q = positiveGapMass T q +
      (Ncount 0 T : ℝ) / (2 * unfoldedCutoff T) -
      sampledHeightIncrement smoothCount T q - 2 * sampledRightLandauLine T q := by
  rw [correctedMidpointHorizontalArgument_eq, sampledHorizontalArgument_eq_zeroPairs hT hq]
  ring

/-- A sampled height increment is a single sum over actual complex roots. -/
theorem sampledHeightIncrement_eq_zeroSum (f : ℝ → ℝ) (T q : ℝ) :
    sampledHeightIncrement f T q = realSum T (fun ρ => f (zeroPairTip T q ρ.im) - f ρ.im) /
      unfoldedCutoff T := by
  rw [realSum_eq_copies] <;> rfl

/-- The argument increment written entirely in roots and their analytic orders.
The first sum is over ordered root pairs and the second has one gamma integral
per root, weighted by its order. -/
theorem sampledArgumentIncrement_eq_rootSums {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledArgumentIncrement T q =
      ((∑ ρ ∈ cutoff T, ∑ σ ∈ cutoff T,
        (zeroMult ρ : ℝ) * (zeroMult σ : ℝ) * zeroPairStep T q ρ.im σ.im) -
        (∑ ρ ∈ cutoff T, (zeroMult ρ : ℝ) * ∫ u in ρ.im..zeroPairTip T q ρ.im, Zeta23.mu u)) /
          unfoldedCutoff T := by
  rw [sampledArgumentIncrement_eq_zeroPairs_sub_gamma hT hq, positiveGapMass_eq_zeroPairSum,
    sampledHeightIncrement_eq_zeroSum, realSum, ← sub_div]
  simp only [smoothCount_sub]

/-- The exact gamma drift has an unconditional first correction. -/
theorem sampledGammaDrift_first_correction {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => Real.log T * (q - sampledHeightIncrement smoothCount T q))
      atTop (𝓝 (2 * (1 + Real.log (2 * Real.pi)) * q)) := by
  apply (sampledArgument_sub_gap_first_correction hq).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [sampledArgumentIncrement_eq_zeroPairs_sub_gamma hT hq.le]
  ring

end RiemannResearch.Analysis.MontgomeryPrimeTrace
