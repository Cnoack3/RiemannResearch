import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.PrimeContourGaussianOccurrence
import RiemannResearch.Analysis.PrimeRectangleTruncation
import RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
import RiemannResearch.Analysis.SignedMellinContourCurvature
import RiemannResearch.Analysis.ReciprocalMellinCutoffs
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Pointwise reciprocal Mellin certificates under RH

Source: user-provided signed contour and subquadratic cutoff criteria.
A finite critical-line hypothesis already suffices for complex cancellation.
The corrected truncated score is bounded uniformly over regular upper heights.
-/

noncomputable section
open Zeta23

namespace RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
open ActualZeroOrdinate

/-- Cancellation takes place before taking real parts, at every real frequency. -/
theorem rectangle_eq_decoded_of_energy_zero {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hb : cutoff A = ∅) (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T)
    (hz : horizontalEnergy T = 0) (u : ℝ) :
    primeRectangleAmplitude A T u = decodedPhaseSum A T u := by
  have hall := (horizontalEnergy_eq_zero_iff T).mp hz
  have hc : coshCorrection T u = 0 := by
    rw [coshCorrection, ActualZeroOrdinate.sum]
    apply Finset.sum_eq_zero
    intro ρ hρ
    simp [hall ρ hρ]
  rw [decodedPhaseSum_eq hA hb, primeRectangleAmplitude_eq_raw hA hAT hb hreg,
    exact_signed_correction, hc, sub_zero]

/-- RH kills the energy and the whole residual, with all multiplicities retained. -/
theorem energy_and_residual_zero_of_RH (hRH : RiemannHypothesis)
    {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hb : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    horizontalEnergy T = 0 ∧ ∀ u : ℝ, contourResidual A T u = 0 := by
  have hz : horizontalEnergy T = 0 := by
    apply (horizontalEnergy_eq_zero_iff T).mpr
    intro ρ hρ
    obtain ⟨⟨hζ, h0, h1⟩, _, _⟩ := mem_cutoff.mp hρ
    exact RH.riemannHypothesis_iff_strip_zeros_on_line.mp hRH ρ hζ h0 h1
  refine ⟨hz, fun u => ?_⟩
  rw [contourResidual, rectangle_eq_decoded_of_energy_zero hA hAT hb hreg hz u,
    sub_self, Complex.zero_re]

/-- The score is exactly the negative signed right-edge tail at any cutoff. -/
theorem truncatedScore_eq_neg_tail_of_RH (hRH : RiemannHypothesis)
    {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hb : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (X : ℕ) :
    truncatedReciprocalScore A T X =
      -(T ^ 2 * (primeRectangleAmplitude A T T⁻¹ - truncatedPrimeRectangle X A T T⁻¹).re) := by
  rw [← scaled_sub_truncated_eq_rectangle,
    (energy_and_residual_zero_of_RH hRH hA hAT hb hreg).2, mul_zero, zero_sub, neg_neg]

/-- The correction is one-sided. The estimate alone does not fix the sign of the score. -/
theorem corrected_subquadratic_mem_of_RH (hRH : RiemannHypothesis)
    {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hb : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (hT : 2 ≤ T) :
    let s := truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊
    let e := chebyshevTailFactor / Real.sqrt (Real.log T)
    0 ≤ s + e ∧ s + e ≤ 2 * e := by
  dsimp only
  have he := reciprocal_error_subquadratic_le hAT hT
  rw [(energy_and_residual_zero_of_RH hRH hA hAT hb hreg).2, mul_zero, zero_sub, abs_neg] at he
  obtain ⟨hl, hu⟩ := abs_le.mp he
  constructor <;> linarith only [hl, hu]

/-- This threshold works at every regular height above it, without a subsequence. -/
theorem corrected_subquadratic_lt_of_RH (hRH : RiemannHypothesis)
    {A T ε : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hb : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (hT : 2 ≤ T)
    (hε : 0 < ε) (hlog : (2 * chebyshevTailFactor / ε) ^ 2 < Real.log T) :
    truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ +
      chebyshevTailFactor / Real.sqrt (Real.log T) < ε := by
  refine lt_of_le_of_lt (corrected_subquadratic_mem_of_RH hRH hA hAT hb hreg hT).2 ?_
  have hs := Real.sqrt_lt_sqrt (sq_nonneg _) hlog
  rw [Real.sqrt_sq_eq_abs] at hs
  have ht := (div_lt_iff₀ hε).mp ((le_abs_self _).trans_lt hs)
  rw [← mul_div_assoc, div_lt_iff₀ (Real.sqrt_pos.mpr ((sq_nonneg _).trans_lt hlog))]
  exact ht.trans_eq (mul_comm _ _)

#print axioms corrected_subquadratic_lt_of_RH
#print axioms truncatedScore_eq_neg_tail_of_RH

end RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
