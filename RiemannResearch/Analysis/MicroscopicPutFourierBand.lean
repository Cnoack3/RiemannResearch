import RiemannResearch.Analysis.TentFourierInversion

/-! # Band-limited Fourier readings of a tied pair

The corrected Baluyot--Goldston--Suriajaya--Turnage-Butterbaugh dyadic
Montgomery theorem, https://arxiv.org/abs/2501.14545, uses the band
|α| ≤ 1. For the put on distance, a tie has payoff q, while inversion
restricted to any band [-B,B] recovers at most 2Bq² at a tie.
This is a test-kernel computation, independent of the arithmetic theorem.
-/
noncomputable section

open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicPutFourierBand

open TentFourierInversion MarkedFourierTail TentFourierIntegral

def putBandMass (q B : ℝ) : ℝ := ∫ α in (-B)..B, tentTransform q α

theorem putBandMass_le (q : ℝ) {B : ℝ} (hB : 0 ≤ B) : putBandMass q B ≤ 2 * B * q^2 := by
  have hi : Integrable (tentTransform q) := (tentTransform_integrable_complex q).re
  have h := intervalIntegral.integral_mono_on (a := -B) (b := B) (by linarith)
    hi.intervalIntegrable (g := fun _ : ℝ => q^2) intervalIntegrable_const
    (fun α _ => tentTransform_le_mass q α)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h.trans_eq (by ring)

/-- The full inverse transform at a tie equals q. -/
theorem fullPutMass {q : ℝ} (hq : 0 ≤ q) :
    (∫ α : ℝ, (tentTransform q α : ℂ)) = (q : ℂ) := by
  simpa [tent, max_eq_left hq] using integral_tentTransform_phase q hq 0

/-- Absolute payoff missing when the unit band is integrated at a tie. -/
theorem tie_missing_unitBand {q : ℝ} (hq : 0 ≤ q) :
    q - 2*q^2 ≤ tent q 0 - putBandMass q 1 := by
  have h := putBandMass_le q (B := 1) zero_le_one
  simp only [tent, abs_zero, sub_zero, max_eq_left hq]
  linarith

/-- Capturing a prescribed positive fraction of a tied pair requires a
bandwidth at least that fraction divided by twice the strike. -/
theorem bandwidth_needed {q B η : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hread : η*q ≤ putBandMass q B) : η / (2*q) ≤ B := by
  have h := hread.trans (putBandMass_le q hB)
  apply (div_le_iff₀ (by positivity : 0 < 2*q)).mpr
  apply le_of_mul_le_mul_right _ hq
  exact h.trans_eq (by ring)

#print axioms bandwidth_needed
end RiemannResearch.Analysis.MicroscopicPutFourierBand
