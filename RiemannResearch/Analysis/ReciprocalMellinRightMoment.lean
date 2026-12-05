import RiemannResearch.Analysis.ReciprocalMellinLeftReflection
import RiemannResearch.Analysis.ReciprocalMellinBoundaryCancellation
import RiemannResearch.Analysis.RightLogExcessSquare

/-! # The right-half zero moment of the reflected contour
This finite comparison retains analytic multiplicity. Its remainder is one-sided.
-/
noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicReciprocalMellin
open ActualZeroOrdinate ZeroOrdinate ReciprocalMellinSides

/-- Cosine-weighted quadratic moment of the strictly right-of-line zeros. -/
def rightCosineEnergy (T : ℝ) : ℝ :=
  realSum T (fun ρ => if 1/2 < ρ.re then
    Real.cos (T⁻¹ * ρ.im) * (ρ.re - 1/2)^2 else 0)

theorem cosineHorizontalEnergy_eq_twice_right (T : ℝ) :
    cosineHorizontalEnergy T = 2 * rightCosineEnergy T :=
  weighted_horizontal_sq_eq_twice_right T (fun t => Real.cos (T⁻¹*t))

/-- The two fixed-side scores and the reflected physical Abel score recover
the right-half moment up to a nonnegative, explicitly bounded remainder. -/
theorem gammaTop_rightMoment_error {T : ℝ} (hT : 4 ≤ T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    let e := gammaTopScore T + 2*rightScore T + bottomScore T - rightCosineEnergy T
    0 ≤ e ∧ e ≤ horizontalEnergy T * (4*(Real.cosh (1/2)-1)*(T⁻¹)^2) := by
  dsimp only
  have h1 : (1 : ℝ) ≤ T := by linarith
  have h0 : T ≠ 0 := by linarith
  have h := signed_reciprocal_curvature_error (by norm_num : (0 : ℝ) < 1)
    ActualZeroReciprocalConstant.cutoff_one_empty h1 hT hr
  dsimp only at h
  have he : gammaTopScore T + 2*rightScore T + bottomScore T - rightCosineEnergy T =
      T^2 * (rightDefect 1 T T⁻¹ + boundaryDefect 1 T T⁻¹ -
        cosineHorizontalEnergy T * ((T⁻¹)^2/2)) := by
    rw [gammaTopScore_eq_sub h1 hr, leftTopScore, rightScore, boundaryScore,
      cosineHorizontalEnergy_eq_twice_right]
    field_simp [h0] <;> ring
  rw [he]
  refine ⟨mul_nonneg (sq_nonneg _) h.1, ?_⟩
  calc
    _ ≤ T^2 * (horizontalEnergy T * (4*(Real.cosh (1/2)-1)*(T⁻¹)^4)) :=
      mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)
    _ = _ := by field_simp [h0] <;> ring

theorem quartic_gammaTop_iff_RH :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ Y : ℝ, B ≤ Y ∧ 1 ≤ Y ∧
      average quarticWindow gammaTopScore Y < -2*rightConstant - bottomConstant + ε) ↔
      RiemannHypothesis :=
  cofinal_gammaTop_iff_RH (by unfold quarticWindow; fun_prop)
    (by norm_num [quarticWindow]) (by norm_num [quarticWindow])
    (fun _ _ => by unfold quarticWindow; positivity) quarticWindow_mass

#print axioms cosineHorizontalEnergy_eq_twice_right
#print axioms gammaTop_rightMoment_error
#print axioms quartic_gammaTop_iff_RH
end RiemannResearch.Analysis.DyadicReciprocalMellin
