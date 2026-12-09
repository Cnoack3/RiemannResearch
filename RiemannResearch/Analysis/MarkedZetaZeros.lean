import RiemannResearch.Analysis.MarkedPalmHorizontalSupport
import RiemannResearch.Analysis.ReciprocalMellinCutoffs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Marked zeta zeros and the finite reciprocal Mellin test

Source: the user-selected working paper *Marked zeta zeros and the Riemann
hypothesis*, 4 December 2026, Theorems 2 and 3 and equations (5)–(7).
It supplies the marked support criterion, the signed detector, and the
prescribed prime cutoff. The finite inequality below retains the error radius
for the right edge while all other contour terms remain in the score.
-/

noncomputable section

open MeasureTheory Zeta23
open scoped MeasureTheory

namespace RiemannResearch.Analysis.MarkedZetaZeros

open ActualZeroOrdinate LowFrequencyMellinPrimeDetector StationaryMarkedPalmSequence

/-- The same finite upper certificate bounds the sum of all horizontal charges through T. -/
theorem horizontalEnergy_div_four_le_prescribed_upper {A T : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hAT : A ≤ T) (hT : 2 ≤ T)
    (hreg : ∀ s, IsNontrivialZero s → s.im ≠ T) :
    horizontalEnergy T / 4 ≤
      truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ +
        chebyshevTailFactor / Real.sqrt (Real.log T) := by
  have hpos := lt_of_lt_of_le hA hAT
  have hwin := horizontalEnergy_mul_le hA hAT hb hreg (inv_nonneg.mpr hpos.le)
    (show T⁻¹ * T ≤ 1 by simp [hpos.ne'])
  have hscaled := mul_le_mul_of_nonneg_left hwin (sq_nonneg T)
  have hcancel : T ^ 2 * (horizontalEnergy T * (T⁻¹ ^ 2 / 4)) =
      horizontalEnergy T / 4 := by
    field_simp [hpos.ne']
  rw [hcancel] at hscaled
  have htail := (abs_le.mp (reciprocal_error_subquadratic_le hAT hT)).2
  exact hscaled.trans (by linarith only [htail])

/-- The exact nonnegative contribution of a single zero gives a lower bound
for the upper certificate in equation (7) at every regular cutoff containing it. -/
theorem zero_charge_le_prescribed_reciprocal_upper {A T : ℝ} {ρ : ℂ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hAT : A ≤ T) (hT : 2 ≤ T)
    (hreg : ∀ s, IsNontrivialZero s → s.im ≠ T) (hρ : ρ ∈ cutoff T) :
    (zeroMult ρ : ℝ) * (ρ.re - 1 / 2) ^ 2 / 4 ≤
      truncatedReciprocalScore A T ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊ +
        chebyshevTailFactor / Real.sqrt (Real.log T) := by
  have hone : (zeroMult ρ : ℝ) * (ρ.re - 1 / 2) ^ 2 ≤ horizontalEnergy T :=
    Finset.single_le_sum (fun s _ => mul_nonneg (Nat.cast_nonneg (zeroMult s))
      (sq_nonneg (s.re - 1 / 2))) hρ
  exact (div_le_div_of_nonneg_right hone (by norm_num : (0:ℝ) ≤ 4)).trans
    (horizontalEnergy_div_four_le_prescribed_upper hA hb hAT hT hreg)

/-- The stationary limiting law has zero absolute marks at every index almost
surely. Coverage of every actual horizontal mark is then equivalent to the
cofinal finite prime certificate. -/
theorem stationary_marks_and_prescribed_reciprocal_certificate
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℤ → Ω → ℝ) (hf : ∀ j, Integrable (f j) μ) (hnonneg : ∀ j, 0 ≤ᵐ[μ] f j)
    (hstationary : IndexStationaryMarkMeans μ f)
    (hmean : (∫ ω, f 0 ω ∂μ) = 0)
    {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    (∀ᵐ ω ∂μ, ∀ j : ℤ, f j ω = 0) ∧
      (CoversActualHorizontalMarks μ (f 0) ↔
        CofinalReciprocalCertificate A (fun T => ⌈T ^ 2 / Real.sqrt (Real.log T)⌉₊)
          (fun T => chebyshevTailFactor / Real.sqrt (Real.log T))) := by
  refine ⟨marked_limit_no_exception μ f hf hnonneg hstationary hmean, ?_⟩
  exact (coversActualHorizontalMarks_iff_RH_of_stationary_zero_mean
    μ f hf hnonneg hstationary hmean).trans
    (cofinal_subquadratic_reciprocal_iff_RH hA hb).symm

#print axioms zero_charge_le_prescribed_reciprocal_upper
#print axioms stationary_marks_and_prescribed_reciprocal_certificate

end RiemannResearch.Analysis.MarkedZetaZeros
