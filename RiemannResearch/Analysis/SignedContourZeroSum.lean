/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SumHorizontal
import RiemannResearch.Analysis.ZeroSumArch
import RiemannResearch.Analysis.ZeroSumProbeGamma
import RiemannResearch.Analysis.ZeroSumFourier
import RiemannResearch.Analysis.ZeroSumFilterBand

/-! # Substituting actual zeta zero sums in the signed contour and prime trace

Write P for the strict pair count, K for the sum of the arctangent increments
on the right line, and S = P − K for the sum of the increments of the sawtooth
over the entire zero set. The two gamma terms are G (central line) and R
(right line). The exact identities are A = P − G, H = S + (R − G),
A − H = K − R. The probe energy E is the integral of the squared norm of
the Guinand–Weil amplitude. All identities retain occurrences and clipping.

We prove H − S = O(q/(T log² T)) uniformly and K → q at fixed positive width.
The sum S retains the microscopic crossings. Its proposed negative sine
limit is equivalent to the signed prime trace limit at each width.
The Fourier filter in ZeroSumFilter gives a sufficient one-sided estimate.
See the accompanying research note for definitions and the sources of the
two explicit formulas. The fixed-width arithmetic estimate remains open.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap

/-- The signed comparison of the sawtooth sum against the squared Weil amplitude. -/
def zeroSumFunctional (T q : ℝ) : ℝ :=
  sampledZeroSawtooth T q + ∫ u in (0 : ℝ)..q, ‖explicitZeroProbe T u‖ ^ 2

/-- One finite formula for each of A, E and H. All zero sums use the actual zeros. -/
theorem signedContour_zero_sum_formulas {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledArgumentIncrement T q = sampledZeroSawtooth T q + sampledRightPoisson T q -
      sampledHeightIncrement smoothCount T q ∧
    primeProbeEnergy T q = (∫ u in (0 : ℝ)..q, ‖explicitZeroProbe T u‖ ^ 2) ∧
    sampledHorizontalArgument T q = sampledZeroSawtooth T q + sampledArchDifference T q := by
  refine ⟨?_, primeProbeEnergy_eq_actual_zero_integral T q, sampledHorizontalArgument_eq_zeroSawtooth hT hq⟩
  rw [sampledZeroSawtooth_eq_pairs_sub_poisson hT hq, sub_add_cancel,
    sampledArgumentIncrement_eq_zeroPairs_sub_gamma hT hq]

theorem sampledPrimeTrace_eq_zeroSumFunctional {T q : ℝ} (hT : 1 < T) (hq : 0 ≤ q) :
    sampledArgumentIncrement T q + primeProbeEnergy T q =
      zeroSumFunctional T q + (sampledRightPoisson T q - sampledHeightIncrement smoothCount T q) := by
  obtain ⟨hA, hE, _⟩ := signedContour_zero_sum_formulas hT hq
  rw [hA, hE, zeroSumFunctional]
  ring

/-- The exact discrepancy between the original trace and the two zero functionals
has a positive second-order coefficient at every fixed positive width. -/
theorem sampledPrimeTrace_sub_zeroSumFunctional_log_sq {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => Real.log T ^ 2 *
      (sampledArgumentIncrement T q + primeProbeEnergy T q - zeroSumFunctional T q))
      atTop (𝓝 (2 * q * ∑' n, rightLandauSquareTerm n)) := by
  apply (sampledRightPoisson_sub_gamma_log_sq_tendsto hq).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [sampledPrimeTrace_eq_zeroSumFunctional hT hq]
  ring

theorem sampledHorizontalArgument_sub_zeroSum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T q : ℝ}, 1 < T → 0 ≤ q →
      |sampledHorizontalArgument T q - sampledZeroSawtooth T q| ≤ C*q/(T * Real.log T ^ 2) := by
  obtain ⟨C,hC,h⟩ := sampledArchDifference_bound
  refine ⟨C,hC,?_⟩
  intro T q hT hq
  rw [(signedContour_zero_sum_formulas hT hq).2.2, add_sub_cancel_left]
  exact h hT hq

/-- Substitute the absolutely convergent zero sum for the horizontal term
in the original expansion. The error is uniform in the unfolded width. -/
theorem sampledPrimeTrace_zero_sum_expansion :
    ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 ≤ q →
      |sampledArgumentIncrement T q + primeProbeEnergy T q -
        (sampledZeroSawtooth T q + (q - sineGapMass q) + primeProbeFirstCorrection q / Real.log T)|
          ≤ C * (q / Real.log T ^ 2) := by
  obtain ⟨B,hB,hb⟩ := sampledPrimeTrace_horizontal_expansion
  obtain ⟨K,hK,hk⟩ := sampledHorizontalArgument_sub_zeroSum_bound
  refine ⟨B+K, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hb] with T hT hh
  intro q hq
  have hl := Real.log_pos hT
  have hg : |sampledHorizontalArgument T q - sampledZeroSawtooth T q| ≤ K * (q / Real.log T ^ 2) := by
    rw [← mul_div_assoc]
    exact (hk hT hq).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) hT.le))
  obtain ⟨hl₁,hu₁⟩ := abs_le.mp (hh q hq)
  obtain ⟨hl₂,hu₂⟩ := abs_le.mp hg
  rw [abs_le, add_mul]
  exact ⟨by linarith only [hl₁,hl₂], by linarith only [hu₁,hu₂]⟩

theorem sampledPrimeTrace_tendsto_zero_iff_zeroSawtooth {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q + primeProbeEnergy T q) atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => sampledZeroSawtooth T q) atTop (𝓝 (sineGapMass q - q)) := by
  have h := ((sampledArchDifference_log_sq_tendsto hq).div_atTop Real.tendsto_log_atTop).div_atTop
    Real.tendsto_log_atTop
  have hd : Tendsto (fun T : ℝ => sampledArchDifference T q) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    field_simp [(Real.log_pos hT).ne']
  rw [sampledPrimeTrace_tendsto_zero_iff_horizontal hq]
  constructor
  · intro hh
    have hs := hh.sub hd
    rw [sub_zero] at hs
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    rw [(signedContour_zero_sum_formulas hT hq).2.2, add_sub_cancel_right]
  · intro hs
    have hh := hs.add hd
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact (signedContour_zero_sum_formulas hT hq).2.2.symm

end RiemannResearch.Analysis.MontgomeryPrimeTrace

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledArgumentIncrement_eq_rootSums' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledArgumentIncrement_eq_rootSums

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.zeroSawtooth_sub_abs_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zeroSawtooth_sub_abs_summable

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.rightPoissonAngle_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rightPoissonAngle_hasSum

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeProbe_zeroTerm_abs_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeProbe_zeroTerm_abs_summable

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.signedContour_zero_sum_formulas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signedContour_zero_sum_formulas

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledHorizontalArgument_sub_zeroSum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledHorizontalArgument_sub_zeroSum_bound

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeProbePole_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeProbePole_error

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.primeProbeGamma_sub_zeroSum_first_correction_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeProbeGamma_sub_zeroSum_first_correction_error

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledRightPoisson_first_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledRightPoisson_first_correction

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledPrimeTrace_sub_zeroSumFunctional_log_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledPrimeTrace_sub_zeroSumFunctional_log_sq

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledPrimeTrace_zero_sum_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledPrimeTrace_zero_sum_expansion

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledPrimeTrace_tendsto_zero_iff_zeroSawtooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledPrimeTrace_tendsto_zero_iff_zeroSawtooth

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.three_zeroSumTriangles_eventually_eq_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms three_zeroSumTriangles_eventually_eq_gap

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.zeroSumFilterBandUpper_iff_sineWindowMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zeroSumFilterBandUpper_iff_sineWindowMoment

/--
info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.sampledPrimeTrace_of_zeroSumFilterBandUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledPrimeTrace_of_zeroSumFilterBandUpper

end RiemannResearch.Analysis.MontgomeryPrimeTrace
