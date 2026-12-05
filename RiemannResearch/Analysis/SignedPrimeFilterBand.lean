/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandContourTruncation
import RiemannResearch.Analysis.BandEuler
import RiemannResearch.Analysis.BandFlatMixed
import RiemannResearch.Analysis.BandHorizontalTransform
import RiemannResearch.Analysis.BandMesh
import RiemannResearch.Analysis.BandSpectral

/-! # What the signed prime contour proves for the filtered power

For every fixed width and radius at least one, the original band energy
minus the filtered energy of the horizontal Abel amplitude tends to 4q².
This constant comes from the coherent term at zero frequency. It drops
out of the difference of two bands, including the part above frequency
one. The horizontal term can be written solely using the finite Fourier
transform of the inclusive horizontal argument.

The outstanding bound is now on that single squared transform. Its
threshold is the mass of the filter against min(|α|,1) on the line.
The equivalence and the implication to the rational-width trace are
proved here. The bound itself remains open. See SIGNED_PRIME_FILTER_BAND.md
for the complete arithmetic interpretation, exact formulas and references.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap

/-- The complete contour and its horizontal part differ by the central mass
in the filtered second moment. The band radius can exceed one. -/
theorem zeroSumFilterBand_sub_horizontal_tendsto (q : ℝ) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun T : ℝ => zeroSumFilterBandEnergy T q B - horizontalBandEnergy T q B)
      atTop (𝓝 (4*q^2)) := by
  have hp : 0 < B := zero_lt_one.trans_le hB
  have h := (((flatBandMixed_tendsto q hp).const_mul 2).sub (flatBandEnergy_tendsto q hp)).sub
    (horizontalBandEnergy_sub_centered_tendsto q hB)
  rw [show 2*(4*q^2) - 4*q^2 - 0 = 4*q^2 by ring] at h
  apply h.congr'
  filter_upwards with T
  rw [zeroSumFilterBandEnergy_eq_flat_decomposition]
  ring

/-- With both boundary terms removed the same limiting comparison holds. -/
theorem zeroSumFilterBand_sub_horizontalTransform_tendsto (q : ℝ) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun T : ℝ => zeroSumFilterBandEnergy T q B - horizontalTransformEnergy T q B)
      atTop (𝓝 (4*q^2)) := by
  have h := (zeroSumFilterBand_sub_horizontal_tendsto q hB).sub
    (horizontalTransformEnergy_sub_horizontal_tendsto q hB)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with T
  ring

/-- Unconditional agreement of the filtered power and the horizontal
Fourier power in the shell 1 ≤ |α| < B. -/
theorem zeroSumFilter_highBand_sub_horizontalTransform_tendsto (q : ℝ) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun T : ℝ => (zeroSumFilterBandEnergy T q B - zeroSumFilterBandEnergy T q 1) -
      (horizontalTransformEnergy T q B - horizontalTransformEnergy T q 1))
      atTop (𝓝 0) := by
  have h := (zeroSumFilterBand_sub_horizontalTransform_tendsto q hB).sub
    (zeroSumFilterBand_sub_horizontalTransform_tendsto q (le_refl 1))
  rw [sub_self] at h
  apply h.congr'
  filter_upwards with T
  ring

/-- Total target with the unit atom at zero frequency removed. -/
def horizontalFilterTarget (q : ℝ) : ℝ :=
  8*sineWindowEnergy q - sineWindowEnergy (2*q) - 4*q^2

theorem horizontalFilterTarget_eq {q : ℝ} (hq : 0 ≤ q) :
    horizontalFilterTarget q = (∫ α : ℝ, zeroSumFilter q α) -
      2 * (∫ α in (0:ℝ)..1, (1-α)*zeroSumFilter q α) := by
  have hm := zeroSumFilter_model hq
  rw [flatFilter_zero] at hm
  unfold horizontalFilterTarget
  linarith only [hm]

/-- Open estimate for the filtered transform of the inclusive horizontal argument. -/
def HorizontalTransformBandUpper : Prop :=
  ∀ q : ℚ, 0 < q → ∀ B : ℝ, 1 ≤ B → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, horizontalTransformEnergy T q B ≤ horizontalFilterTarget q + ε

theorem zeroSumFilterBandUpper_iff_horizontalTransform :
    ZeroSumFilterBandUpper ↔ HorizontalTransformBandUpper := by
  constructor
  · intro h q hq B hB ε he
    have hl := zeroSumFilterBand_sub_horizontalTransform_tendsto (q:ℝ) hB
    filter_upwards [h q hq B hB _ (half_pos he),
      hl.eventually_const_lt (sub_lt_self _ (half_pos he))]
      with T hu hv
    unfold horizontalFilterTarget
    linarith only [hu,hv]
  · intro h q hq B hB ε he
    have hl := zeroSumFilterBand_sub_horizontalTransform_tendsto (q:ℝ) hB
    filter_upwards [h q hq B hB _ (half_pos he),
      hl.eventually_lt_const (lt_add_of_pos_right _ (half_pos he))]
      with T hu hv
    unfold horizontalFilterTarget at hu
    linarith only [hu,hv]

theorem sampledPrimeTrace_of_horizontalTransformBandUpper (h : HorizontalTransformBandUpper)
    (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q) atTop (𝓝 0) :=
  (sampledPrimeTrace_of_zeroSumFilterBandUpper
    (zeroSumFilterBandUpper_iff_horizontalTransform.mpr h) q hq).1

end RiemannResearch.Analysis.MontgomeryPrimeTrace

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.contourFilterBandEnergy_primePrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contourFilterBandEnergy_primePrefix

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.ordinateSum_eq_horizontal_add_gamma_add_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ordinateSum_eq_horizontal_add_gamma_add_euler

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.projectedZeroPower_euler_integral_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms projectedZeroPower_euler_integral_error

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.eventually_bandContourMeshEnergy_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_bandContourMeshEnergy_error

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.eventual_zeroSumFilterBandEnergy_le_model_log_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventual_zeroSumFilterBandEnergy_le_model_log_range

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.eventual_zeroSumFilterBandEnergy_le_model_of_shortWindow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventual_zeroSumFilterBandEnergy_le_model_of_shortWindow

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.bandBulkFlat_error_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bandBulkFlat_error_integral

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.flatBandMixed_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flatBandMixed_tendsto

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.horizontalTransformEnergy_eq_sine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms horizontalTransformEnergy_eq_sine

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.zeroSumFilterBand_sub_horizontalTransform_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zeroSumFilterBand_sub_horizontalTransform_tendsto

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.zeroSumFilter_highBand_sub_horizontalTransform_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zeroSumFilter_highBand_sub_horizontalTransform_tendsto

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.zeroSumFilterBandUpper_iff_horizontalTransform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zeroSumFilterBandUpper_iff_horizontalTransform

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledPrimeTrace_of_horizontalTransformBandUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledPrimeTrace_of_horizontalTransformBandUpper

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.zeroSumFilterBandUpper_of_spectralIntervals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zeroSumFilterBandUpper_of_spectralIntervals

end RiemannResearch.Analysis.MontgomeryPrimeTrace
