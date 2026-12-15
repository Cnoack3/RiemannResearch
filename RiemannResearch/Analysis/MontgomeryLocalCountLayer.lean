import RiemannResearch.Analysis.MontgomeryCountStopLoss
import RiemannResearch.Analysis.MicroscopicRankDilation
import RiemannResearch.Analysis.MicroscopicRankWindows
import RiemannResearch.Analysis.MicroscopicRetainedProfile
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.MontgomeryWindowTranslationLoss
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import Mathlib.Tactic

/-!
# Stop-loss counts for the actual two-width test

All integrals use the full real line and the complete sorted list through
T. This avoids end corrections. The rank truncation is monotone for each
middle integral, even though its definition is a signed second difference.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MicroscopicSelbergPrimeTrace MicroscopicRankCover
open ActualZeroOrdinate OrdinateWindowVariance

def layerEnergy (T r : ℝ) (J : ℕ) :=
  let h := r / (Real.log T / (2 * Real.pi))
  (∫ t : ℝ, retained J (population (Ncount 0 T) (cutoffOrdinate T) h t)) / T

def layerMiddle (T r : ℝ) (J : ℕ) :=
  let h := r / (Real.log T / (2 * Real.pi))
  let k := population (Ncount 0 T) (cutoffOrdinate T) h
  (∫ t : ℝ, crossLayers J (k t) (k (t + h))) / T / 2

theorem population_full (T h t : ℝ) :
    (population (Ncount 0 T) (cutoffOrdinate T) h t : ℝ) = fullPulseCount T h t := by
  rw [population_eq]
  exact cutoffOrdinate_sum T (fun x => pulse (x - h) x t)

theorem layerEnergy_full (T r : ℝ) :
    layerEnergy T r (Ncount 0 T) = unfoldedWindowEnergy T r := by
  have he (h t : ℝ) :
      retained (Ncount 0 T) (population (Ncount 0 T) (cutoffOrdinate T) h t) =
      fullPulseCount T h t ^ 2 := by
    rw [retained_sq, population_full]
    unfold population lineLabels
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  unfold layerEnergy
  dsimp only
  simp_rw [he]
  exact integral_fullPulseCount_sq _ _

theorem layerEnergy_le {T : ℝ} (ht : 1 < T) (r : ℝ) (J : ℕ) :
    layerEnergy T r J ≤ unfoldedWindowEnergy T r := by
  let h := r / (Real.log T / (2 * Real.pi))
  change _ ≤ ActualZeroWindowVariance.actualPhysicalTriangleEnergy T h
  rw [← integral_fullPulseCount_sq]
  apply div_le_div_of_nonneg_right _ (zero_lt_one.trans ht).le
  apply integral_mono (retained_integrable (cutoffOrdinate_monotone T) _ J h)
    (fullPulseCount_integrable T h)
  intro t
  dsimp only
  rw [← population_full, retained]
  exact sub_le_self _ (by positivity)

theorem layerMiddle_eq {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) (J : ℕ) :
    4 * layerMiddle T r J = layerEnergy T (2 * r) J - 2 * layerEnergy T r J := by
  let h := r / (Real.log T / (2 * Real.pi))
  have hh : 0 ≤ h := div_nonneg hr (div_nonneg (Real.log_pos ht).le (by positivity))
  have hi := crossLayers_integral (cutoffOrdinate_monotone T) (Ncount 0 T) J hh
  unfold layerMiddle layerEnergy
  dsimp only
  rw [mul_div_assoc 2 r, ← mul_div_assoc 2 _ T, ← sub_div, ← hi]
  ring

theorem layerMiddle_full {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    layerMiddle T r (Ncount 0 T) = middleIntegral T r := by
  have h := layerMiddle_eq ht hr.le (Ncount 0 T)
  rw [layerEnergy_full, layerEnergy_full] at h
  linarith only [h, middleIntegral_eq ht hr]

theorem layerMiddle_bounds {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (J : ℕ) :
    0 ≤ layerMiddle T r J ∧ layerMiddle T r J ≤ middleIntegral T r := by
  let h := r / (Real.log T / (2 * Real.pi))
  have hh : 0 ≤ h := div_nonneg hr.le (div_nonneg (Real.log_pos ht).le (by positivity))
  let x := cutoffOrdinate T
  let n := Ncount 0 T
  let k := population n x h
  have hi (j : ℕ) : Integrable (fun t => crossLayers j (k t) (k (t + h))) := by
    have hx : Monotone x := cutoffOrdinate_monotone T
    have hu := retained_integrable hx n j h
    have hv : Integrable (fun t => retained j (k (t + h))) := hu.comp_add_right h
    have hw := retained_integrable hx n j (2 * h)
    simp_rw [crossLayers, k, ← population_double n x hh]
    exact ((hw.sub hu).sub hv).div_const 2
  have hp := (zero_lt_one.trans ht).le
  constructor
  · exact div_nonneg (div_nonneg (integral_nonneg fun _ => (crossLayers_bounds _ _ _).1) hp)
      (by norm_num)
  rw [← layerMiddle_full ht hr]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  apply div_le_div_of_nonneg_right _ hp
  apply integral_mono (hi J) (hi n)
  intro t
  have hk : k t + k (t + h) ≤ n := by
    unfold k
    rw [← population_double n x hh]
    unfold population lineLabels
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  exact (crossLayers_bounds J _ _).2.trans_eq (crossLayers_full hk).symm

theorem layerEnergy_dilation (T r : ℝ) (J : ℕ) :
    layerEnergy T (2 * r) J - 3 / 2 * layerEnergy T r J = rankDilation T r J + sineDilation r := by
  let h := r / (Real.log T / (2 * Real.pi))
  have hw (x : ℕ → ℝ) (i j : ℕ) :
      (if j ≤ i + J ∧ i ≤ j + J then max (2 * h - |x i - x j|) 0 else 0) -
      3 / 2 * (if j ≤ i + J ∧ i ≤ j + J then max (h - |x i - x j|) 0 else 0) =
      (if j ≤ i + J ∧ i ≤ j + J then pairWeight h (x i) (x j) else 0) := by
    unfold pairWeight
    split <;> ring
  unfold layerEnergy rankDilation
  dsimp only
  rw [mul_div_assoc 2 r, sub_add_cancel, ← mul_div_assoc (3 / 2:ℝ) _ T, ← sub_div,
    retained_integral (cutoffOrdinate_monotone T), retained_integral (cutoffOrdinate_monotone T)]
  unfold h at hw
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, hw]

theorem layerRemainder_identity {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (J : ℕ) :
    observedDilation T r - rankDilation T r J =
      4 * (middleIntegral T r - layerMiddle T r J) +
        (unfoldedWindowEnergy T r - layerEnergy T r J) / 2 := by
  unfold observedDilation
  linarith only [layerEnergy_dilation T r J, layerMiddle_eq ht hr.le J, middleIntegral_eq ht hr]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
