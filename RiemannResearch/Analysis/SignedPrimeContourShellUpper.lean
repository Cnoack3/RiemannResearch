/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SampledHorizontalMidpoint
import RiemannResearch.Analysis.SignedPrimeContourGapTrace

/-! # One-sided horizontal contour estimates sufficient for strict-gap cancellation

A sparse upper bound near zero for the uncorrected midpoint argument
controls the whole equal-ordinate mass. Bounds on increments between positive
rational widths then give the required signed trace limit. Both hypotheses
are upper bounds. The lower comparison comes from nonnegativity of physical
window variance via MontgomeryOrdinateIntervalUpper. No lower contour
estimate or vanishing collision assumption is imposed.

The two arithmetic upper estimates remain open. Source: the signed horizontal
contour in SampledHorizontalArgument and the actual zero pair comparison in
MontgomeryOrdinateIntervalUpper.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap ActualZeroCollisionCertificate

/-- Excess of the uncorrected midpoint observable over the target sine tail. -/
def midpointTailError (T q : ℝ) : ℝ :=
  sampledMidpointHorizontalArgument T q - ∫ x in Ioi q, Real.sinc (Real.pi * x) ^ 2

/-- At an arbitrarily small positive width chosen for each tolerance, only
an eventual upper bound is required. -/
def SparseMidpointUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, 0 < q ∧ (q : ℝ) < ε ∧
    ∀ᶠ T : ℝ in atTop, midpointTailError T q ≤ ε

/-- The midpoint anchor cancels from every shell between positive widths. -/
def RationalMidpointShellUpper : Prop :=
  ∀ a b : ℚ, 0 < a → a < b → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, midpointTailError T b - midpointTailError T a ≤ ε

/-- The uncorrected midpoint discrepancy retains half the collision excess,
up to a vanishing error from the right line and the mean count. -/
theorem midpointTailError_sub_gap_collision {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => midpointTailError T q - (positiveGapMass T q - sineGapMass q) -
      ((actualCollision T : ℝ) / (2 * unfoldedCutoff T) - 1 / 2)) atTop (𝓝 0) := by
  have h := ((sampledArgument_sub_gap_first_correction hq).div_atTop Real.tendsto_log_atTop).sub
    ((sampledRightLandauLine_tendsto_zero q hq.le).const_mul 2)
  simp only [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [midpointTailError, ← sineGapMass_sub_width_add_half hq.le,
    sampledMidpointHorizontalArgument_eq, sampledArgumentIncrement_eq_horizontal_add_right hT hq.le]
  field_simp [(Real.log_pos hT).ne'] <;> ring

/-- A sparse upper bound at the origin alone yields horizontal multiplicity
one in mean square, with the complete squared multiplicity in the numerator. -/
theorem half_collision_limit_of_sparseMidpointUpper (hsmall : SparseMidpointUpper) :
    Tendsto (fun T : ℝ => (actualCollision T : ℝ) / (2 * unfoldedCutoff T))
      atTop (𝓝 (1 / 2)) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    filter_upwards [normalized_anchor_diagonal_half.eventually_const_lt hl,
      eventually_gt_atTop (1 : ℝ)] with T ht hT
    have hD : 0 ≤ unfoldedCutoff T :=
      div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity)
    have hc : Ncount 0 T ≤ actualCollision T := by rw [actualCollision_eq_count_add_excess]; omega
    exact ht.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  · intro u hu
    let δ := (u - 1 / 2) / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨q, hq, hqδ, hqT⟩ := hsmall δ hδ
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hs := (sineGapMass_increment_bounds hq'.le).2
    rw [show sineGapMass 0 = 0 by simp [sineGapMass], sub_zero, sub_zero] at hs
    filter_upwards [hqT, (midpointTailError_sub_gap_collision hq').eventually_const_lt
      (neg_lt_zero.mpr hδ), eventually_gt_atTop (1 : ℝ)] with T hupper herror hT
    dsimp only [δ] at hqδ hupper herror
    linarith only [hqδ, hupper, herror, hs, positiveGapMass_nonneg hT q, hu]

theorem collision_limit_of_sparseMidpointUpper (hsmall : SparseMidpointUpper) :
    Tendsto (fun T : ℝ => (actualCollision T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) := by
  have h := (half_collision_limit_of_sparseMidpointUpper hsmall).const_mul 2
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  apply h.congr'
  filter_upwards with T
  rw [← div_div]
  ring

private theorem midpointTailError_sub_gap (hsmall : SparseMidpointUpper) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => midpointTailError T q - (positiveGapMass T q - sineGapMass q))
      atTop (𝓝 0) := by
  simpa only [sub_self, sub_add_cancel, add_zero] using
    (midpointTailError_sub_gap_collision hq).add
      ((half_collision_limit_of_sparseMidpointUpper hsmall).sub_const (1 / 2))

theorem positiveGapPCC_of_midpoint_upper
    (hsmall : SparseMidpointUpper) (hshell : RationalMidpointShellUpper) : PositiveGapPCC := by
  apply positiveGapPCC_of_rationalShellUpper_and_collision _ (collision_limit_of_sparseMidpointUpper hsmall)
  intro a b ha hab ε hε
  have hb : (0 : ℝ) < b := by exact_mod_cast ha.trans_lt hab
  have hε3 : 0 < ε / 3 := by positivity
  have hbT := (midpointTailError_sub_gap hsmall hb).eventually_const_lt (neg_lt_zero.mpr hε3)
  rcases ha.eq_or_lt with he | ha'
  · subst a
    let δ := min (ε / 3) (b : ℝ)
    obtain ⟨q, hq, hqδ, hqT⟩ := hsmall δ (lt_min hε3 hb)
    have hqb : q < b := by
      have hh : (q : ℝ) < b := hqδ.trans_le (min_le_right _ _)
      exact_mod_cast hh
    filter_upwards [hqT, hshell q b hq hqb (ε / 3) hε3, hbT,
      eventually_gt_atTop (1 : ℝ)] with T hupper hband herror hT
    have hd : δ ≤ ε / 3 := min_le_left _ _
    simp only [Rat.cast_zero, show sineGapMass 0 = 0 by simp [sineGapMass], sub_zero]
    linarith only [hd, hupper, hband, herror, positiveGapMass_nonneg hT 0]
  · have ha'' : (0 : ℝ) < a := by exact_mod_cast ha'
    filter_upwards [hshell a b ha' hab (ε / 3) hε3, hbT,
      (midpointTailError_sub_gap hsmall ha'').eventually_lt_const hε3] with T hband htip hbase
    linarith only [hband, htip, hbase]

/-- Sufficient one-sided contour estimates for the requested prime trace at
every positive rational width. Both arithmetic estimates are explicit premises. -/
theorem sampledPrimeTrace_tendsto_zero_of_midpoint_upper
    (hsmall : SparseMidpointUpper) (hshell : RationalMidpointShellUpper) (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q) atTop (𝓝 0) :=
  positiveGapPCC_iff_primeProbeTrace.mp (positiveGapPCC_of_midpoint_upper hsmall hshell) q hq

end RiemannResearch.Analysis.MontgomeryPrimeTrace

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.horizontalArgument_jump_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms horizontalArgument_jump_copy

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledArgumentIncrement_eq_horizontal_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledArgumentIncrement_eq_horizontal_add_right

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledRightLandauLine_log_sq_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledRightLandauLine_log_sq_tendsto

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledRightLandauLine_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledRightLandauLine_uniform

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeProbeEnergyExcess_first_correction_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeProbeEnergyExcess_first_correction_error

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.signedTrace_sub_gap_first_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signedTrace_sub_gap_first_correction

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledPrimeTrace_horizontal_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledPrimeTrace_horizontal_expansion

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledPrimeTrace_tendsto_zero_iff_midpoint_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledPrimeTrace_tendsto_zero_iff_midpoint_tail

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.collision_limit_of_sparseMidpointUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_limit_of_sparseMidpointUpper

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledPrimeTrace_tendsto_zero_of_midpoint_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledPrimeTrace_tendsto_zero_of_midpoint_upper

end RiemannResearch.Analysis.MontgomeryPrimeTrace
