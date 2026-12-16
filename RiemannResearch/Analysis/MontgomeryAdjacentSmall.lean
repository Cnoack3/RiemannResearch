import RiemannResearch.Analysis.MontgomeryAdjacentReverse
import RiemannResearch.Analysis.MontgomeryLocalErrorRange
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryDyadicWidthCriterion
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.HighDilationBounds
import Mathlib.Tactic

/-!
# The small-width end of the adjacent test

Keep both secant slacks, all ties and the exact model correction.
The joint shrinking-width limit below is unconditional. A fixed
positive width is a different quantifier.
-/
noncomputable section
open MeasureTheory Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate

namespace AdjacentSmooth

def correction (r : ℝ) := 2*sineWindowEnergy (2*r) - 3*sineWindowEnergy r - r

theorem slack_identity (T r : ℝ) :
    adjacentResidual T r =
      r*(rightGapSlope T r - 1) + leftSlack T r r + 2*rightSlack T r r - correction r := by
  unfold adjacentResidual windowError correction leftSlack rightSlack
  rw [sub_self,energy_zero_full,← two_mul r]
  ring

theorem correction_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ correction r ∧ correction r ≤ 29*Real.pi^2/18*r^4 := by
  have he : correction r = 8*modelIntegral r + 2*∫ u in (0:ℝ)..r, sineGapMass u := by
    unfold correction
    linarith only [modelIntegral_eq r, show sineWindowEnergy r =
      r + 2*∫ u in (0:ℝ)..r, sineGapMass u from rfl]
  rw [he]
  constructor
  · have hm : 0 ≤ modelIntegral r := by
      apply intervalIntegral.integral_nonneg hr
      intro u hu
      exact sub_nonneg.mpr (sineGapMass_mono (by linarith [hu.1] : u ≤ 2*u))
    have hz : sineGapMass 0 = 0 := by simp [sineGapMass]
    have hn : 0 ≤ ∫ u in (0:ℝ)..r, sineGapMass u :=
      intervalIntegral.integral_nonneg hr (fun u hu => hz ▸ sineGapMass_mono hu.1)
    positivity
  · have hc : Continuous (fun u : ℝ => Real.pi^2/9*u^3) := by fun_prop
    have hu := intervalIntegral.integral_mono_on (μ:=volume) hr
      sineGapMass_mono.intervalIntegrable (hc.intervalIntegrable 0 r)
      (fun u h => sineGapMass_le_cubic h.1)
    rw [intervalIntegral.integral_const_mul,integral_pow] at hu
    norm_num at hu
    linarith only [hu,modelMiddle_quartic hr]

theorem slope_floor {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    r*(normalizedOrdinateCollision T - 1 + 2*positiveGapMass T r) -
        29*Real.pi^2/18*r^4 ≤ adjacentResidual T r := by
  obtain ⟨hl,hu⟩ := gapSlacks_nonneg ht hr le_rfl
  rw [slack_identity,rightGapSlope]
  linarith only [hl,hu,(correction_bounds hr.le).2]

theorem small_bound {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) (hu : 2 * r ≤ 1) :
    |adjacentResidual T r| ≤ (7*unfoldedWindowEnergy T 1 + 14)*r := by
  have h (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
      |windowError T x| ≤ (unfoldedWindowEnergy T 1 + 2)*x := by
    have hs := unfoldedWindowEnergy_scale_le ht hx hy 1
    rw [mul_one] at hs
    have hn := unfoldedWindowEnergy_mono T ht hx
    rw [energy_zero_full] at hn
    obtain ⟨h1,h2⟩ := model_bounds hx
    rw [windowError,abs_le]
    constructor <;> nlinarith only [hs,hn,h1,h2,hx,sq_nonneg x,mul_le_mul_of_nonneg_right hy hx]
  obtain ⟨h1,h2⟩ := abs_le.mp (h r hr (by linarith))
  obtain ⟨h3,h4⟩ := abs_le.mp (h (2*r) (by positivity) hu)
  rw [adjacentResidual,abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]

theorem shrinking {r : ℝ → ℝ} (hr : ∀ᶠ T in atTop, 0 ≤ r T)
    (h : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun T => adjacentResidual T (r T)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := energy_envelope
  have hl := h.const_mul (14*C+14)
  rw [mul_zero] at hl
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hc 1 zero_le_one,hr,h.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    hl.eventually_lt_const he,eventually_gt_atTop (1:ℝ)] with T hC hp hs hu ht
  rw [Real.dist_eq,sub_zero]
  exact (small_bound ht hp (by linarith)).trans_lt
    ((mul_le_mul_of_nonneg_right (by linarith only [hC] :
        7*unfoldedWindowEnergy T 1 + 14 ≤ 14*C + 14) hp).trans_lt hu)

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.slack_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slack_identity

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.slope_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms slope_floor

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.AdjacentSmooth.shrinking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shrinking

end AdjacentSmooth
end RiemannResearch.Analysis.MontgomeryPrimeTrace
