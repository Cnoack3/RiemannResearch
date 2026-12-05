/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomeryPrimeProbeFirstCorrection
import RiemannResearch.Analysis.MontgomerySmoothSampleDrift
import RiemannResearch.Analysis.SampledHorizontalMidpoint
import RiemannResearch.Analysis.SampledRightLandauFMZ

/-! # Signed contour comparison for positive gaps of actual zero occurrences

The prime probe and the smooth counting drift give explicit reciprocal-logarithm
corrections. The strictly positive-gap discrepancy still enters at order one.
The signed half-contour separates the horizontal endpoints from the right line.
Source: the user's signed prime contour question and the project contour identities.
-/

noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter Set Zeta23 MontgomeryPositiveGap ActualZeroOrdinate ActualZeroDiscrepancy DyadicZeroWasserstein
open scoped Topology

/-- The deterministic first-order coefficient in the signed trace minus the
sharp strict-gap discrepancy. The first term is the smooth counting drift,
and the second comes from the centered prime-power sum. -/
def signedTraceFirstCorrection (q : ℝ) : ℝ :=
  2 * (1 + Real.log (2 * Real.pi)) * q + primeProbeFirstCorrection q

/-- Fixed-width smooth-count drift stated without the negligible endpoint
correction. All windows are sampled at actual zero occurrences. -/
theorem sampledArgument_sub_gap_first_correction {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => Real.log T *
      (sampledArgumentIncrement T q - positiveGapMass T q + q))
      atTop (𝓝 (2 * (1 + Real.log (2 * Real.pi)) * q)) := by
  have hD : Tendsto unfoldedCutoff atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const (by positivity)
  have hs := positiveGapMass_sub_sampledArgument_logarithmic_drift (R := fun _ => q)
    hq (Eventually.of_forall fun _ => le_rfl) (hD.const_div_atTop q)
  have hv := ((hs.neg).mul_const q).add
    ((tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop).const_div_atTop (Real.pi * q ^ 2))
  rw [show -(-2 * (1 + Real.log (2 * Real.pi))) = 2 * (1 + Real.log (2 * Real.pi)) by ring, add_zero] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  change -(Real.log T * ((positiveGapMass T q - sampledArgumentIncrement T q) /
    q - (1 - q / (2 * unfoldedCutoff T)))) * q + Real.pi * q ^ 2 / T =
    Real.log T * (sampledArgumentIncrement T q - positiveGapMass T q + q)
  unfold unfoldedCutoff
  field_simp [hq.ne', Real.pi_ne_zero, (zero_lt_one.trans hT).ne', (Real.log_pos hT).ne'] <;> ring

/-- The two provably small terms have a determined first-order coefficient.
The strict-positive-gap discrepancy itself remains in the expression. -/
theorem signedTrace_sub_gap_first_correction {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => Real.log T *
      ((sampledArgumentIncrement T q + primeProbeEnergy T q) -
        (positiveGapMass T q - sineGapMass q)))
      atTop (𝓝 (signedTraceFirstCorrection q)) := by
  have h := (sampledArgument_sub_gap_first_correction hq).add
    (primeProbeEnergyExcess_first_correction_tendsto hq.le)
  apply h.congr'
  filter_upwards with T
  change Real.log T * (sampledArgumentIncrement T q - positiveGapMass T q + q) +
    Real.log T * (primeProbeEnergy T q - (q - sineGapMass q)) = _
  ring

/-- An unconditional one-sided estimate for the actual signed trace, with
the complete logarithmic drift and an arbitrarily small coefficient error. -/
theorem eventually_signedTrace_ge_first_correction {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, -sineGapMass q + (signedTraceFirstCorrection q - ε) / Real.log T <
      sampledArgumentIncrement T q + primeProbeEnergy T q := by
  have h := (signedTrace_sub_gap_first_correction hq).eventually_const_lt
    (sub_lt_self _ hε)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T hc hT
  have h' : (signedTraceFirstCorrection q - ε) / Real.log T <
      (sampledArgumentIncrement T q + primeProbeEnergy T q) -
        (positiveGapMass T q - sineGapMass q) :=
    (div_lt_iff₀ (Real.log_pos hT)).2 (by rwa [mul_comm])
  linarith only [h', positiveGapMass_nonneg hT q]

/-- After reflection the two vertical edges have the following positive
second-order coefficient. Only the horizontal term can have an order-one limit. -/
theorem sampledArgument_sub_horizontal_log_sq_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => Real.log T ^ 2 *
      (sampledArgumentIncrement T q - sampledHorizontalArgument T q))
      atTop (𝓝 (2 * (q * ∑' n, rightLandauSquareTerm n))) := by
  apply ((sampledRightLandauLine_log_sq_tendsto q hq).const_mul 2).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [sampledArgumentIncrement_eq_horizontal_add_right hT hq]
  ring

/-- The Euler term has the opposite sign from the required negative sine hole. -/
theorem eventually_sampledHorizontalArgument_lt_sampledArgument {q : ℝ} (hq : 0 < q) :
    ∀ᶠ T : ℝ in atTop, sampledHorizontalArgument T q < sampledArgumentIncrement T q := by
  have hC : 0 < 2 * (q * ∑' n, rightLandauSquareTerm n) :=
    mul_pos (by norm_num) (mul_pos hq rightLandauSquare_tsum_pos)
  filter_upwards [(sampledArgument_sub_horizontal_log_sq_tendsto hq.le).eventually_const_lt hC]
    with T h
  exact sub_pos.mp (pos_of_mul_pos_right h (sq_nonneg (Real.log T)))

/-- After retaining the horizontal endpoints, a common height threshold
and constant work for every nonnegative unfolded width. -/
theorem sampledPrimeTrace_horizontal_expansion :
    ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q →
      |sampledArgumentIncrement T q + primeProbeEnergy T q -
        (sampledHorizontalArgument T q + (q - sineGapMass q) +
         primeProbeFirstCorrection q / Real.log T)| ≤ C * (q / Real.log T ^ 2) := by
  obtain ⟨K, hK, hp⟩ := primeProbeEnergyExcess_first_correction_error
  obtain ⟨A, hA, hright⟩ := sampledRightLandauLine_uniform
  refine ⟨2 * A + K, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hright] with T hT hR
  intro q hq
  have hv := hR q hq
  let E := primeProbeEnergyExcess T q - primeProbeFirstCorrection q / Real.log T
  have he : sampledArgumentIncrement T q + primeProbeEnergy T q -
      (sampledHorizontalArgument T q + (q - sineGapMass q) +
        primeProbeFirstCorrection q / Real.log T) = 2 * sampledRightLandauLine T q + E := by
    rw [sampledArgumentIncrement_eq_horizontal_add_right hT hq]
    dsimp only [E, primeProbeEnergyExcess]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (A * (q / Real.log T ^ 2)) + K * (q / Real.log T ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) (hp hT hq)
    _ = _ := by ring

/-- Equivalent finite-height bound when the symmetric argument is used at
the anchor. Keep the full ordered collision count, including all cross terms. -/
theorem sampledPrimeTrace_midpoint_expansion :
    ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q →
      |sampledArgumentIncrement T q + primeProbeEnergy T q -
        (sampledMidpointHorizontalArgument T q -
          (ActualZeroCollisionCertificate.actualCollision T : ℝ) / (2 * unfoldedCutoff T) +
          (q - sineGapMass q) + primeProbeFirstCorrection q / Real.log T)| ≤
        C * (q / Real.log T ^ 2) := by
  simpa only [sampledMidpointHorizontalArgument_eq, add_sub_cancel_right] using
    sampledPrimeTrace_horizontal_expansion

end RiemannResearch.Analysis.MontgomeryPrimeTrace
