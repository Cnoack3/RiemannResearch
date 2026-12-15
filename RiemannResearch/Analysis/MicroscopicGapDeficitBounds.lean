import RiemannResearch.Analysis.HighDilationBounds
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.MontgomeryGapIntegratedCriterion
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import Mathlib.Tactic

/-!
# Two different bounds on the signed positive-gap deficit

The upper bound is uniform as the fixed width grows. The lower bound
stays bounded as the fixed width shrinks. These directions suffice to
iterate a one-sided comparison without assuming a collision limit.
-/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate ActualZeroWindowVariance
open MontgomeryPrimeTrace MicroscopicSelbergPrimeTrace

theorem collision_le_unit_energy {T : ℝ} (ht : 1 < T) :
    normalizedOrdinateCollision T ≤ unfoldedWindowEnergy T 1 := by
  have hh := (unfoldedWindowEnergy_secant_bounds ht le_rfl zero_lt_one).1
  rw [sub_zero,div_one] at hh
  have h0 : 0 ≤ unfoldedWindowEnergy T 0 :=
    div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _)
      (by linarith : 0 ≤ T)
  unfold normalizedOrdinateCollision
  linarith only [hh,h0,positiveGapMass_nonneg ht 0]

def GapBounds (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ r : ℝ, 0 < r → ∀ᶠ T : ℝ in atTop,
    0 ≤ normalizedOrdinateCollision T ∧ normalizedOrdinateCollision T ≤ K ∧
    integratedGapDeficit T r ≤ normalizedOrdinateCollision T + 1 ∧
    -(K+1)*(1+r) ≤ integratedGapDeficit T r

theorem gapBounds_exist : ∃ K : ℝ, GapBounds K := by
  obtain ⟨C,hC,h⟩ := energy_envelope
  refine ⟨2*C,by positivity,?_⟩
  intro r hr
  filter_upwards [eventually_gt_atTop (1:ℝ),h 1 zero_le_one,h r hr.le,
    eventually_physicalTriangle_ge_sq_sub hr hr] with T ht hc hu hl
  have hc0 : 0 ≤ normalizedOrdinateCollision T := by
    unfold normalizedOrdinateCollision
    have hlog := Real.log_pos ht
    have ht0 := zero_lt_one.trans ht
    positivity
  have hc1 : normalizedOrdinateCollision T ≤ 2*C :=
    (collision_le_unit_energy ht).trans (hc.trans_eq (by ring))
  change r^2-r ≤ unfoldedWindowEnergy T r at hl
  have he := unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht hr
  change _ = r * (normalizedOrdinateCollision T - 1 - integratedGapDeficit T r) at he
  obtain ⟨hs,hs'⟩ := model_bounds hr.le
  refine ⟨hc0,hc1,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [he,hl,hs']
  · apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [he,hs,hu,mul_nonneg hr.le hc0,mul_nonneg hC hr.le,
      mul_nonneg hC (sq_nonneg r),sq_nonneg r]

theorem observedDilation_eq_deficits {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    observedDilation T r = r/2*(normalizedOrdinateCollision T - 1) +
      r*(3/2 * integratedGapDeficit T r - 2 * integratedGapDeficit T (2*r)) := by
  have ha := unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht hr
  have hb := unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht
    (show 0 < 2*r by positivity)
  unfold observedDilation sineDilation normalizedOrdinateCollision
  linarith only [ha,hb]

end RiemannResearch.Analysis.MontgomeryPositiveGap
