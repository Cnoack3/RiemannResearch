/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SampledHorizontalArgument

/-! # Symmetric horizontal argument at the anchor of a zeta gap

Averaging the one-sided horizontal arguments at the sampled zero restores
half its full ordinate multiplicity to the forward reading. Summing over
copies gives half the ordered collision count. We retain the off-diagonal
equal-ordinate excess in the finite identity. Only the single-copy diagonal
has a known normalized limit, one half. After subtracting the excess, the
outstanding comparison is with the positive half-line tail of the squared
sinc function. The upper endpoint always uses the inclusive convention.

The jump identity is supplied by SampledHorizontalArgument. For the
horizontal multiplicity convention see Goldston, Lee, Schettler and Suriajaya,
Pair correlation conjecture for the zeros of the Riemann zeta-function I,
https://doi.org/10.1112/mtk.70127.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap
  ActualZeroCollisionCertificate OrdinateCollisionCertificate

/-- The midpoint of the two one-sided values at the anchor. -/
def midpointHorizontalArgument (a : ℝ) : ℝ :=
  (inclusiveHorizontalArgument a + exclusiveHorizontalArgument a) / 2

/-- The tip remains inclusive, including a tip clipped to the height cutoff. -/
def sampledMidpointHorizontalArgument (T q : ℝ) : ℝ :=
  (∑ i : Copies T,
    (inclusiveHorizontalArgument (min T (copyOrdinate T i + q / unfoldingScale T)) -
      midpointHorizontalArgument (copyOrdinate T i))) / unfoldedCutoff T

/-- The sum over anchor jumps counts every ordered pair of occurrences at
the same ordinate, including the same occurrence twice. -/
theorem sum_horizontalArgument_jump_copy (T : ℝ) :
    (∑ i : Copies T, (inclusiveHorizontalArgument (copyOrdinate T i) -
      exclusiveHorizontalArgument (copyOrdinate T i))) = (actualCollision T : ℝ) := by
  classical
  have he : (∑ i : Copies T, actualOrdinateMultiplicity T (copyOrdinate T i)) =
      actualCollision T := by
    unfold actualOrdinateMultiplicity actualCollision occurrenceCollision
    exact Finset.sum_congr rfl fun i _ =>
      (collision_row_eq_ordinateMultiplicity (copyOrdinate T) i).symm
  simp_rw [horizontalArgument_jump_copy]
  rw [← Nat.cast_sum, he]

/-- The midpoint shift contains the exact full collision mass at every width. -/
theorem sampledMidpointHorizontalArgument_eq (T q : ℝ) :
    sampledMidpointHorizontalArgument T q = sampledHorizontalArgument T q +
      (actualCollision T : ℝ) / (2 * unfoldedCutoff T) := by
  let a := copyOrdinate T
  let b := fun i : Copies T => min T (a i + q / unfoldingScale T)
  let H := inclusiveHorizontalArgument
  let J := exclusiveHorizontalArgument
  have he (i : Copies T) : H (b i) - midpointHorizontalArgument (a i) =
      (H (b i) - H (a i)) + (H (a i) - J (a i)) / 2 := by
    unfold midpointHorizontalArgument
    dsimp only [H, J]
    ring
  have hj : (∑ i : Copies T, (H (a i) - J (a i))) = (actualCollision T : ℝ) :=
    sum_horizontalArgument_jump_copy T
  change (∑ i : Copies T, (H (b i) - midpointHorizontalArgument (a i))) / unfoldedCutoff T =
    (∑ i : Copies T, (H (b i) - H (a i))) / unfoldedCutoff T + _
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, hj, add_div, div_div]

/-- The midpoint reading with the distinct-label equal-height contribution removed.
The excess includes analytic repetitions and distinct roots at identical heights. -/
def correctedMidpointHorizontalArgument (T q : ℝ) : ℝ :=
  sampledMidpointHorizontalArgument T q -
    (occurrenceExcess (copyOrdinate T) : ℝ) / (2 * unfoldedCutoff T)

/-- Only the actual diagonal, counted once per analytic occurrence, remains
after the equal-ordinate excess is subtracted. -/
theorem correctedMidpointHorizontalArgument_eq (T q : ℝ) :
    correctedMidpointHorizontalArgument T q = sampledHorizontalArgument T q +
      (Ncount 0 T : ℝ) / (2 * unfoldedCutoff T) := by
  rw [correctedMidpointHorizontalArgument, sampledMidpointHorizontalArgument_eq,
    actualCollision, occurrenceCollision_eq_card_add_excess, card_copies, Nat.cast_add, add_div]
  ring

theorem sampledArgumentIncrement_add_prime_eq_midpoint {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledArgumentIncrement T q + primeProbeEnergy T q =
      sampledMidpointHorizontalArgument T q -
        (occurrenceExcess (copyOrdinate T) : ℝ) / (2 * unfoldedCutoff T) -
        (Ncount 0 T : ℝ) / (2 * unfoldedCutoff T) +
        2 * sampledRightLandauLine T q + primeProbeEnergy T q := by
  change sampledArgumentIncrement T q + primeProbeEnergy T q =
    correctedMidpointHorizontalArgument T q - (Ncount 0 T : ℝ) / (2 * unfoldedCutoff T) +
      2 * sampledRightLandauLine T q + primeProbeEnergy T q
  rw [correctedMidpointHorizontalArgument_eq, sampledArgumentIncrement_eq_horizontal_add_right hT hq]
  ring

theorem normalized_anchor_diagonal_half :
    Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (2 * unfoldedCutoff T)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  apply (h.div_const 2).congr'
  filter_upwards with T
  rw [div_div, mul_comm]

theorem correctedMidpointHorizontalArgument_zero (T : ℝ) :
    correctedMidpointHorizontalArgument T 0 = (Ncount 0 T : ℝ) / (2 * unfoldedCutoff T) := by
  have he (i : Copies T) : min T (copyOrdinate T i) = copyOrdinate T i :=
    min_eq_right (mem_cutoff.mp i.1.property).2.2
  rw [correctedMidpointHorizontalArgument_eq]
  simp only [sampledHorizontalArgument, sampledHeightIncrement, zero_div, add_zero, he, sub_self,
    Finset.sum_const_zero, zero_add]

/-- The complete positive half-line sine hole has mass one half. At width q
the part beyond the tip is the residual after subtracting the initial hole. -/
theorem sineGapMass_sub_width_add_half {q : ℝ} (hq : 0 ≤ q) :
    sineGapMass q - q + 1 / 2 = ∫ x in Ioi q, Real.sinc (Real.pi * x) ^ 2 := by
  have hi : IntegrableOn (fun x : ℝ => Real.sinc (Real.pi * x) ^ 2) (Ioi (0 : ℝ)) := by
    by_contra hn
    have hh := integral_undef hn
    rw [integral_sinc_sq_pi_Ioi] at hh
    norm_num at hh
  have h := intervalIntegral.integral_Ioi_sub_Ioi hi hq
  rw [integral_sinc_sq_pi_Ioi, primeSineHoleMass_eq] at h
  linarith only [h]

/-- The difference between the midpoint reading with excess removed and
the desired signed prime trace tends unconditionally to the sine tail. -/
theorem correctedMidpointHorizontalArgument_sub_trace_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => correctedMidpointHorizontalArgument T q -
      (sampledArgumentIncrement T q + primeProbeEnergy T q)) atTop
      (𝓝 (∫ x in Ioi q, Real.sinc (Real.pi * x) ^ 2)) := by
  have h := (sampledPrimeTrace_sub_horizontal_tendsto hq).neg.add normalized_anchor_diagonal_half
  rw [show -(q - sineGapMass q) = sineGapMass q - q by ring,
    sineGapMass_sub_width_add_half hq] at h
  apply h.congr'
  filter_upwards with T
  rw [correctedMidpointHorizontalArgument_eq]
  ring

/-- Exact characterization of the remaining arithmetic estimate for each q.
No premise about the size of the equal-ordinate excess is required. -/
theorem sampledPrimeTrace_tendsto_zero_iff_midpoint_tail {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q) atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => correctedMidpointHorizontalArgument T q) atTop
        (𝓝 (∫ x in Ioi q, Real.sinc (Real.pi * x) ^ 2)) := by
  have h := correctedMidpointHorizontalArgument_sub_trace_tendsto hq
  constructor
  · intro ht
    simpa only [sub_add_cancel, add_zero] using h.add ht
  · intro hm
    simpa only [sub_sub_cancel, sub_self] using hm.sub h

theorem positiveGapPCC_iff_midpoint_tail :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T : ℝ => correctedMidpointHorizontalArgument T q) atTop
        (𝓝 (∫ x in Ioi (q : ℝ), Real.sinc (Real.pi * x) ^ 2)) := by
  rw [positiveGapPCC_iff_primeProbeTrace]
  constructor <;> intro h q hq
  · exact (sampledPrimeTrace_tendsto_zero_iff_midpoint_tail (by exact_mod_cast hq.le)).mp (h q hq)
  · exact (sampledPrimeTrace_tendsto_zero_iff_midpoint_tail (by exact_mod_cast hq.le)).mpr (h q hq)

end RiemannResearch.Analysis.MontgomeryPrimeTrace
