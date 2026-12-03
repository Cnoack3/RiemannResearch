/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroReciprocalNumerics
import RiemannResearch.Analysis.ActualZeroReciprocalQuartet
import RiemannResearch.Analysis.MontgomeryFejerResolution

/-!
# An unconditional strict Fejér certificate up to height eight

An off-line orbit at this height would already exceed the exact all-sign
reciprocal sum. Removing it leaves only the different-height Fejér remainder,
whose explicit resolving radius makes the unnormalized excess smaller than one.
-/

noncomputable section
open Zeta23

namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroReciprocalConstant

/-- Every resolving bandwidth gives a strict certificate throughout the height
interval. No low-zero table, RH hypothesis, or simplicity premise is used. -/
theorem fejer_sub_analytic_lt_one_through_eight {T R : ℝ} (hT : 1 < T)
    (hheight : T ≤ 8) (hR : fejerResolvingRadius T ≤ R) :
    (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T : ℝ) < 1 := by
  have hall : ∀ ρ ∈ cutoff T, ρ.re = 1 / 2 := by
    intro ρ hρ
    obtain ⟨hz, hpos, hcut⟩ := mem_cutoff.mp hρ
    by_contra hoff
    have hbudget := four_div_one_add_im_sq_le_of_off_line hz hpos hoff
    have hsmall := hbudget.trans_lt reciprocalConstant_lt_one_div_seventeen
    have hden : (0 : ℝ) < 1 + ρ.im ^ 2 := by positivity
    have hlt := (div_lt_iff₀ hden).mp hsmall
    have him : ρ.im ≤ 8 := hcut.trans hheight
    nlinarith only [hlt, mul_nonneg (sub_nonneg.mpr him) (show 0 ≤ 8 + ρ.im by linarith)]
  have hc := (collision_eq_analyticPairCount_iff T).mpr hall
  have hx : distinctZeroCollision T = 0 := by
    have h := collision_eq_analytic_add_distinctZeroCollision T
    omega
  simpa [hx] using (normalized_fejer_sub_analytic_in_collision_unit_interval hT hR).2

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejer_sub_analytic_lt_one_through_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejer_sub_analytic_lt_one_through_eight

end RiemannResearch.Analysis.MontgomeryFormFactor
