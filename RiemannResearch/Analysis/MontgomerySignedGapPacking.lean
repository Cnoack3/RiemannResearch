/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomeryMicroscopicGapPacking
import RiemannResearch.Analysis.MontgomeryGapThreeLower
import RiemannResearch.Analysis.SignedPrimeContourGapTrace

/-!
# Lower bounds for the actual occurrence-sampled argument increment

At fixed unfolded width, the first logarithmic correction in the smooth
count has a positive sign. The finite rank packing estimate then gives an
arithmetic lower bound at every positive width, in particular at width three.
The Montgomery–Taylor proportion and the Riemann–von Mangoldt estimate enter
through the imported distinct-ordinate and signed-contour theorems.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap ActualZeroOrdinate

/-- The gamma main term gives a strictly positive first logarithmic correction
to the signed increment at every fixed positive unfolded width. -/
theorem signed_increment_first_order_lower {q : ℝ} (hq : 0 < q) :
    ∀ᶠ T : ℝ in atTop, positiveGapMass T q - q + 2 * q / Real.log T <
      sampledArgumentIncrement T q := by
  have hl : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hc : 2 * q < 2 * (1 + Real.log (2 * Real.pi)) * q := by
    nlinarith only [mul_pos hl hq]
  filter_upwards [(sampledArgument_sub_gap_first_correction hq).eventually (lt_mem_nhds hc),
    eventually_gt_atTop (1 : ℝ)] with T he hT
  change 2 * q < Real.log T * (sampledArgumentIncrement T q - positiveGapMass T q + q) at he
  have h : 2 * q / Real.log T <
      sampledArgumentIncrement T q - positiveGapMass T q + q :=
    (div_lt_iff₀ (Real.log_pos hT)).mpr (by simpa only [mul_comm (Real.log T)] using he)
  linarith only [h]

/-- One arithmetic lower bound at every positive width, from the
Montgomery–Taylor proportion of distinct critical ordinates. -/
theorem signed_increment_packing_lower {q z : ℝ} (hq : 0 < q) (k : ℕ)
    (hz : z < (k : ℝ) * ThmD.HD 1 - (k : ℝ) * (k + 1) / (2 * q)) :
    ∀ᶠ T : ℝ in atTop, z - q + 2 * q / Real.log T < sampledArgumentIncrement T q := by
  filter_upwards [signed_increment_first_order_lower hq,
    eventually_microscopic_gap_ge_montgomeryTaylor hq k hz] with T hs hg
  linarith only [hs,hg]

/-- At width three, two ranks of genuine positive gaps supply a numerical bound. -/
theorem signed_increment_three_lower :
    ∀ᶠ T : ℝ in atTop, -(2654999 / 1000000) + 6 / Real.log T <
      sampledArgumentIncrement T 3 := by
  filter_upwards [signed_increment_first_order_lower (by norm_num : (0 : ℝ) < 3),
    microscopic_gap_three_gt_345001_div_1000000] with T hs hg
  norm_num at hs
  linarith only [hs,hg]

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.signed_increment_packing_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_increment_packing_lower

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.signed_increment_three_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_increment_three_lower

end RiemannResearch.Analysis.MontgomeryPrimeTrace
