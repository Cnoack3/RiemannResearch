import RiemannResearch.Analysis.MontgomeryMiddleAverage
import RiemannResearch.Analysis.MontgomeryMiddleInterval
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryIntegratedGapDensity
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryWindowTranslationLoss
import Mathlib.Tactic

/-!
# The exact signed width average

Integrating the middle count yields the product of adjacent counts.
The simultaneous-height term disappears before taking any limit.
We keep the translation square and the full sine correction.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open MontgomeryPrimeTrace MicroscopicSelbergPrimeTrace

def middleIntegral (T r : ℝ) := ∫ u in (0:ℝ)..r, middleMass T u

def modelIntegral (r : ℝ) := ∫ u in (0:ℝ)..r, middleModel u

def windowError (T r : ℝ) := unfoldedWindowEnergy T r - sineWindowEnergy r

theorem integral_middle_difference {f : ℝ → ℝ} (hf : Monotone f) (r : ℝ) :
    (∫ u in (0:ℝ)..r, f (2*u) - f u) =
      (∫ u in (0:ℝ)..2*r, f u)/2 - ∫ u in (0:ℝ)..r, f u := by
  have hg : Monotone (fun u : ℝ => f (2*u)) :=
    fun _ _ h => hf (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [intervalIntegral.integral_sub hg.intervalIntegrable hf.intervalIntegrable,
    intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    mul_zero,smul_eq_mul]
  ring

theorem middleIntegral_nonneg {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    0 ≤ middleIntegral T r := by
  apply intervalIntegral.integral_nonneg hr
  intro u hu
  exact sub_nonneg.mpr (positiveGapMass_mono ht (show u ≤ 2*u by linarith [hu.1]))

theorem modelIntegral_eq (r : ℝ) :
    4*modelIntegral r = sineWindowEnergy (2*r) - 2*sineWindowEnergy r := by
  unfold modelIntegral middleModel sineWindowEnergy
  rw [integral_middle_difference sineGapMass_mono]
  ring

theorem middleIntegral_deficit {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    2*(modelIntegral r - middleIntegral T r) =
      r*(integratedGapDeficit T (2*r) - integratedGapDeficit T r) := by
  unfold modelIntegral middleModel middleIntegral middleMass integratedGapDeficit
  rw [integral_middle_difference sineGapMass_mono,
    integral_middle_difference (positiveGapMass_mono ht)]
  field_simp
  ring

theorem middleIntegral_error {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    4*(middleIntegral T r - modelIntegral r) = windowError T (2*r) - 2*windowError T r := by
  unfold windowError
  rw [unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht hr,
    unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit ht (by positivity : 0 < 2*r)]
  linarith only [middleIntegral_deficit ht hr]

theorem middleIntegral_eq {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    4*middleIntegral T r = unfoldedWindowEnergy T (2*r) - 2*unfoldedWindowEnergy T r := by
  have h := middleIntegral_error ht hr
  unfold windowError at h
  linarith only [h,modelIntegral_eq r]

theorem middleIntegral_loss {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    4*middleIntegral T r + windowLoss T r r = 2*unfoldedWindowEnergy T r := by
  rw [middleIntegral_eq ht hr,windowLoss_eq ht hr.le le_rfl,sub_self,
    energy_zero_full,← two_mul]
  ring

theorem middleIntegral_ratio {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    2*middleIntegral T r / r^2 = 2*windowRatio T (2*r) - windowRatio T r := by
  unfold windowRatio
  field_simp
  linarith only [middleIntegral_eq ht hr]

theorem averagedMiddleLower_iff_integral :
    AveragedMiddleLower ↔ ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop, modelIntegral q ≤ middleIntegral T q + ε := by
  constructor
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [h q hq (2*ε/q) (by positivity),eventually_gt_atTop (1:ℝ)] with T hu ht
    have hx := (le_div_iff₀ hr).mp (sub_le_iff_le_add'.mpr hu)
    linarith only [hx,middleIntegral_deficit ht hr]
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [h q hq (q*ε/2) (by positivity),eventually_gt_atTop (1:ℝ)] with T hu ht
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [hu,middleIntegral_deficit ht hr]

/-- Adjacent counts on the whole real line, with both counts drawn from the
same finite list. The half-open convention is specified by fullPulseCount. -/
def adjacentMoment (T h : ℝ) :=
  (∫ t : ℝ, fullPulseCount T h t * fullPulseCount T h (t+h)) / T

theorem adjacentMoment_eq (T : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    2 * adjacentMoment T h = ActualZeroWindowVariance.actualPhysicalTriangleEnergy T (h+h)
      - 2*ActualZeroWindowVariance.actualPhysicalTriangleEnergy T h := by
  let f := fun x t => fullPulseCount T x t ^ 2
  have hi (a : ℝ) : Integrable (f a) := fullPulseCount_integrable T a
  have hs : Integrable (fun t => f h (t+h)) := (hi h).comp_add_right h
  have he (t : ℝ) :
      fullPulseCount T h t * fullPulseCount T h (t+h) =
        (2:ℝ)⁻¹ * ((f (h+h) t - f h t) - f h (t+h)) := by
    unfold f
    rw [fullPulseCount_add T t hh hh]
    ring
  unfold adjacentMoment
  simp_rw [he]
  have hd : Integrable (fun t => f (h+h) t - f h t) := (hi _).sub (hi _)
  rw [integral_const_mul,integral_sub hd hs,integral_sub (hi (h+h)) (hi h),
    integral_add_right_eq_self (f h) h,← integral_fullPulseCount_sq,← integral_fullPulseCount_sq]
  unfold f
  ring

theorem middleIntegral_adjacent {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    2 * middleIntegral T r = adjacentMoment T (r/(Real.log T/(2*Real.pi))) := by
  have h := middleIntegral_eq ht hr
  unfold unfoldedWindowEnergy at h
  rw [two_mul,add_div] at h
  have ha := adjacentMoment_eq T (div_nonneg hr.le
    (div_nonneg (Real.log_pos ht).le (by positivity : 0 ≤ 2*Real.pi)))
  linarith only [h,ha]

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.middleIntegral_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms middleIntegral_adjacent

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.averagedMiddleLower_iff_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms averagedMiddleLower_iff_integral

end RiemannResearch.Analysis.MontgomeryPositiveGap
