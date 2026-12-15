import RiemannResearch.Analysis.MontgomeryMiddleBoundedError
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.MontgomeryMiddleInterval
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryPrimeMiddleComparison
import RiemannResearch.Analysis.MontgomeryPrimeQuinticContrast
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryGapMesh
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.GLSSZeroCounts
import Mathlib.Tactic

/-!
# The wide-width remainder in the three-shell inequality

The common additive error here need not vanish for any fixed width.
The identity retains the collision and the full finite prime term.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap

theorem middleModel_bounds {r : ℝ} (hr : 0 ≤ r) :
    r-1/2 ≤ middleModel r ∧ middleModel r ≤ r := by
  have h1 := (sineGapMass_increment_bounds hr).2
  rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at h1
  have h2 := (sineGapMass_increment_bounds (show r ≤ 2*r by linarith)).2
  unfold middleModel
  constructor <;> linarith only [h1,h2,sineGapMass_lower (show 0 ≤ 2*r by positivity)]

theorem primeMiddle_bounded_error (hf : FujiiArgumentIncrementUpper) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ᶠ T : ℝ in atTop,
      |middlePrime T r - middleMass T r| ≤ B := by
  obtain ⟨C,hc,h⟩ := hf.windowLogBound.middle_bounded_error
  refine ⟨C+2,by positivity,?_⟩
  intro r hr
  have hp := zero_lt_one.trans_le hr
  have hh := middleModel_bounds hp.le
  filter_upwards [h r hr, (Metric.tendsto_nhds.mp (middlePrime_tendsto hp)) 1 one_pos]
    with T h1 h2
  rw [Real.dist_eq,abs_lt] at h2
  rw [abs_le] at h1 ⊢
  constructor <;> linarith only [hh.1,hh.2,h1.1,h1.2,h2.1,h2.2]

def centeredSlope (T r : ℝ) := rightGapSlope T r - 2*r

theorem shellShortfall_eq_slopes (T r : ℝ) :
    2*shellShortfall T r =
      32*centeredSlope T r - 12*centeredSlope T (2*r) + centeredSlope T (4*r) -
      21*normalizedOrdinateCollision T + 2*(quinticCorrection T r + 12*r) := by
  unfold shellShortfall centeredSlope rightGapSlope
  ring

theorem quinticCorrection_linear_error {r : ℝ} (hr : 0 < r) :
    ∀ᶠ T : ℝ in atTop, |quinticCorrection T r + 12*r| ≤ 18 := by
  have hh (x : ℝ) (hx : 0 ≤ x) : x-1/2 ≤ sineGapMass x ∧ sineGapMass x ≤ x := by
    have h := (sineGapMass_increment_bounds hx).2
    rw [show sineGapMass 0 = 0 by simp [sineGapMass]] at h
    exact ⟨sineGapMass_lower hx,by linarith⟩
  obtain ⟨h1,h2⟩ := hh r hr.le
  obtain ⟨h3,h4⟩ := hh (2*r) (by positivity)
  obtain ⟨h5,h6⟩ := hh (4*r) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp (quinticCorrection_limit hr)) 1 one_pos] with T ht
  rw [Real.dist_eq,abs_lt] at ht
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,h1,h2,h3,h4,h5,h6]

/-- The collision term has a favorable sign for the desired direction. -/
theorem shellShortfall_bounded_upper (hf : FujiiArgumentIncrementUpper) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ᶠ T : ℝ in atTop,
      shellShortfall T r ≤ B := by
  obtain ⟨C,hc,h⟩ := hf.windowLogBound.slope_envelope
  refine ⟨45*C/2+18,by positivity,?_⟩
  intro r hr
  filter_upwards [h r hr,h (2*r) (by linarith),h (4*r) (by linarith),
    quinticCorrection_linear_error (zero_lt_one.trans_le hr),eventually_gt_atTop (1:ℝ)]
      with T h1 h2 h4 hQ ht
  have hn : 0 ≤ normalizedOrdinateCollision T := by
    unfold normalizedOrdinateCollision
    have hp := Real.log_pos ht
    have ht0 := zero_lt_one.trans ht
    positivity
  have he := shellShortfall_eq_slopes T r
  unfold centeredSlope at he
  linarith only [he,hn,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h4).2,(abs_le.mp hQ).2]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
