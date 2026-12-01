import RiemannResearch.Analysis.MontgomeryThreeWidthLogarithm
import RiemannResearch.RH.ParetoResidueMovingSineLimit

/-! # The finite Mellin error in the three-width signed average -/

noncomputable section
open MeasureTheory Filter
open RiemannResearch.RH.Pareto.ResidueMellin
namespace RiemannResearch.Analysis.MontgomeryPositiveGap

/-- Error of the three-width signed average between the cumulative finite moving
Mellin pair mass and its sine comparator. The estimate is uniform in the center. -/
theorem threeWidthGapAverage_movingMellin_error {M : ℕ} {c q : ℝ}
    (hM : 2 ≤ M) (hc₁ : (M : ℝ) + 1 ≤ c) (hc₂ : c ≤ 2 * ((M : ℝ) + 1))
    (hq : 0 ≤ q) (hwin : 2 * Real.pi * (3*q) ≤ Real.log ((M : ℝ) + 1)) :
    |threeWidthGapAverage (fun u => (∫ x in (0:ℝ)..u, squarePeriodPair M c x) -
        sineGapMass u) q| ≤ 24*q^2*squarePeriodPairError M := by
  let d := fun u : ℝ => (∫ x in (0:ℝ)..u, squarePeriodPair M c x) - sineGapMass u
  let e := squarePeriodPairError M
  have bound (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 3*q) :
      |∫ u in (0:ℝ)..r, d u| ≤ (r^2 / 2) * e := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := d) (g := fun u => u*e) hr
      (Filter.Eventually.of_forall (fun u hu => by
        have hbudget := (mul_le_mul_of_nonneg_left (hu.2.trans hr')
          (by positivity : 0 ≤ 2*Real.pi)).trans hwin
        simpa only [Real.norm_eq_abs, d, sineGapMass, e] using
          squarePeriod_pair_integral_growingWindow_bound hM hc₁ hc₂ hu.1.le hbudget))
      ((continuous_id.mul continuous_const).intervalIntegrable ..)
    rw [intervalIntegral.integral_mul_const, integral_id] at h
    simpa [Real.norm_eq_abs] using h
  have b₁ := abs_le.mp (bound q hq (by linarith))
  have b₂ := abs_le.mp (bound (2*q) (by linarith) (by linarith))
  have b₃ := abs_le.mp (bound (3*q) (by linarith) le_rfl)
  change |2*(3*(∫ u in (0:ℝ)..q, d u) - 3*(∫ u in (0:ℝ)..(2*q), d u) +
    (∫ u in (0:ℝ)..(3*q), d u))| ≤ 24*q^2*e
  exact abs_le.mpr ⟨by linarith only [b₁.1, b₂.2, b₃.1],
    by linarith only [b₁.2, b₂.1, b₃.2]⟩

end RiemannResearch.Analysis.MontgomeryPositiveGap
