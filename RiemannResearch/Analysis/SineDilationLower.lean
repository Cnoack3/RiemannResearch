import RiemannResearch.Analysis.MicroscopicRankDilation
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# A linear saving in the lower bound for the model dilation

The model variance is increasing, whereas the variance per unit
length is decreasing. At width 3/4 the quartic estimate on the sine
triangle puts the latter below one half.
-/
noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open MontgomeryPositiveGap DyadicGapVarianceDuality

theorem sineVariance_increment {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    sineWindowEnergy a - a^2 ≤ sineWindowEnergy b - b^2 := by
  have hi : IntervalIntegrable (fun u : ℝ => u - 1/2) volume a b :=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  have h : (∫ u in a..b, u - 1/2) ≤ ∫ u in a..b, sineGapMass u :=
    intervalIntegral.integral_mono_on hab hi sineGapMass_mono.intervalIntegrable
      (fun u hu => sineGapMass_lower (ha.trans hu.1))
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ : ℝ => 1/2)
    (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const, smul_eq_mul] at h
  have hb : (∫ u in (0:ℝ)..a, sineGapMass u) + (∫ u in a..b, sineGapMass u) =
      ∫ u in (0:ℝ)..b, sineGapMass u :=
    intervalIntegral.integral_add_adjacent_intervals
      sineGapMass_mono.intervalIntegrable sineGapMass_mono.intervalIntegrable
  unfold sineWindowEnergy
  linarith only [h,hb]

theorem sineVariance_per_width {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a*(sineWindowEnergy b - b^2) ≤ b*(sineWindowEnergy a - a^2) := by
  let f := fun (r u : ℝ) => (r-u) * Real.sinc (Real.pi*u)^2
  have hi (r x y : ℝ) : IntervalIntegrable (f r) volume x y := by
    have hc : Continuous (f r) := by unfold f; fun_prop
    exact hc.intervalIntegrable _ _
  have h : (∫ u in (0:ℝ)..a, b * f a u) ≤ ∫ u in (0:ℝ)..a, a * f b u := by
    refine intervalIntegral.integral_mono_on ha ((hi a 0 a).const_mul _)
      ((hi b 0 a).const_mul _) ?_
    intro u hu
    unfold f
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hu.1)
      (sq_nonneg (Real.sinc (Real.pi*u)))]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have hp : 0 ≤ ∫ u in a..b, f b u :=
    intervalIntegral.integral_nonneg hab fun u hu =>
      mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg _)
  have he := intervalIntegral.integral_add_adjacent_intervals (hi b 0 a) (hi b a b)
  have hz := mul_nonneg ha hp
  rw [sineWindowEnergy_eq,sineWindowEnergy_eq]
  have hz' := congrArg (fun v : ℝ => a*v) he
  dsimp only [f] at h hz hz'
  linarith only [h,hz,hz']

theorem sineVariance_half {r : ℝ} (hr : 3 / 4 ≤ r) :
    sineWindowEnergy r - r^2 ≤ r/2 := by
  have h := sineVariance_per_width (by norm_num : (0:ℝ) ≤ 3/4) hr
  have hu := sineTriangle_le_quartic (by norm_num : (0:ℝ) ≤ 3/4)
  have hm : sineWindowEnergy (3/4) = 3/4 + sineTriangle (3/4) := by
    rw [sineWindowEnergy,sineTriangle,intervalIntegral.integral_const_mul]
  have hπ : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hc : sineWindowEnergy (3/4) - (3/4)^2 ≤ (3/4)/2 := by linarith only [hu,hm,hπ]
  linarith only [h,mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ r)]

theorem sineDilation_lower_quarter {r : ℝ} (hr : 3 / 4 ≤ r) :
    5/2*r^2 - r/4 ≤ sineDilation r := by
  unfold sineDilation
  linarith only [sineVariance_increment (show 0 ≤ r by linarith)
    (show r ≤ 2*r by linarith),sineVariance_half hr]

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.sineDilation_lower_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineDilation_lower_quarter

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
