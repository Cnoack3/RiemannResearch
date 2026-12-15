import RiemannResearch.Analysis.MontgomeryAverageScaleEnds
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryTwoScaleSqueeze
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.MontgomeryMiddleAverage
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# A single signed comparison of two neighboring width integrals

The weight can be identically one under Fujii's upper estimate. With
the growing weight, a finite moment correction beyond an arbitrary
cutoff replaces that premise. The signed comparison itself remains open.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open MontgomeryPrimeTrace MicroscopicSelbergPrimeTrace

open ActualZeroOrdinate ActualZeroCollisionCertificate Asymptotics

def middleGain (w : ℝ → ℝ) (T r : ℝ) :=
  (middleIntegral T r - modelIntegral r +
    (1 - w (2*r)/w r)*windowError T r/2) / w (2*r)

def blendedGain (w : ℝ → ℝ) (T r : ℝ) :=
  middleGain w T r + middleGain w T (2*r)/4

def BlendedLower (w : ℝ → ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    -ε ≤ blendedGain w T q

theorem middleGain_eq {w : ℝ → ℝ} (hw : ∀ r : ℝ, 0 < r → 1 ≤ w r)
    {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    middleGain w T r = r/2*(scaledWindowError w T (2*r)-scaledWindowError w T r) := by
  have h1 := zero_lt_one.trans_le (hw r hr)
  have h2 := zero_lt_one.trans_le (hw (2*r) (by positivity))
  unfold middleGain scaledWindowError
  rw [show middleIntegral T r - modelIntegral r =
    (windowError T (2*r)-2*windowError T r)/4 by linarith only [middleIntegral_error ht hr]]
  field_simp
  ring

theorem blendedGain_eq {w : ℝ → ℝ} (hw : ∀ r : ℝ, 0 < r → 1 ≤ w r)
    {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    blendedGain w T r = r/4*(scaledWindowError w T (2*r) +
      scaledWindowError w T (4*r) - 2*scaledWindowError w T r) := by
  rw [blendedGain,middleGain_eq hw ht hr,middleGain_eq hw ht (by positivity : 0 < 2*r),
    show 2*(2*r) = 4*r by ring]
  ring

theorem blendedLower_iff_twoScale {w : ℝ → ℝ} (hw : ∀ r : ℝ, 0 < r → 1 ≤ w r) :
    BlendedLower w ↔ TwoScaleUpper (scaledWindowError w) := by
  constructor
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [h q hq (q*ε/4) (by positivity),eventually_gt_atTop (1:ℝ)] with T hx ht
    rw [blendedGain_eq hw ht hr] at hx
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [hx]
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [h q hq (4*ε/q) (by positivity),eventually_gt_atTop (1:ℝ)] with T hx ht
    rw [blendedGain_eq hw ht hr]
    have hu := (le_div_iff₀ hr).mp (sub_le_iff_le_add'.mpr hx)
    linarith only [hu]

theorem blendedLower_iff_sine {w : ℝ → ℝ} (hw : ∀ r : ℝ, 0 < r → 1 ≤ w r)
    (he : ScaleEnds (scaledWindowError w)) :
    BlendedLower w ↔ SineWindowMoment := by
  rw [blendedLower_iff_twoScale hw]
  constructor
  · intro h
    apply sineWindowMoment_of_rational
    intro q hq
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hn : (q:ℝ)*w q ≠ 0 := (mul_pos hr (zero_lt_one.trans_le (hw _ hr))).ne'
    have hu := ((h.limit he q hq).mul_const ((q:ℝ)*w q)).add_const (sineWindowEnergy q)
    simpa only [scaledWindowError,div_mul_cancel₀ _ hn,windowError,
      sub_add_cancel,zero_mul,zero_add] using hu
  · intro h
    apply twoScaleUpper_of_limit
    intro q hq
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    simpa only [scaledWindowError,windowError,sub_self,zero_div] using
      ((h q hr).sub_const (sineWindowEnergy q)).div_const ((q:ℝ)*w q)

theorem BlendedLower.pcc_counts {w : ℝ → ℝ} (h : BlendedLower w)
    (hw : ∀ r : ℝ, 0 < r → 1 ≤ w r) (he : ScaleEnds (scaledWindowError w)) :
    PositiveGapPCC ∧ GLSSCountAsymptotics := by
  have hs := (blendedLower_iff_sine hw he).mp h
  refine ⟨positiveGapPCC_of_sineWindowMoment hs,?_⟩
  apply glss_counts_of_horizontal_multiplicity
  have hN := isEquivalent_of_tendsto_one (u := fun T : ℝ => (Ncount 0 T : ℝ))
    (v := fun T : ℝ => T * Real.log T / (2 * Real.pi)) tendsto_count_div_mainTerm
  have hC := isEquivalent_of_tendsto_one (u := fun T : ℝ => (actualCollision T : ℝ))
    (v := fun T : ℝ => T * Real.log T / (2 * Real.pi)) (collision_limit_of_sineWindowMoment hs)
  simpa only [actualCollision_eq_sum_multiplicity_sq,Nat.cast_sum,Nat.cast_pow] using
    hC.trans hN.symm

theorem blendedGain_unit (T r : ℝ) :
    blendedGain (fun _ => 1) T r =
      middleIntegral T r - modelIntegral r +
      (middleIntegral T (2*r)-modelIntegral (2*r))/4 := by
  simp [blendedGain,middleGain]

theorem blendedGain_below {B r : ℝ} (hr : 0 < r) (h : 4*r ≤ B) (T : ℝ) :
    blendedGain (logWidthWeight B) T r = blendedGain (fun _ => 1) T r := by
  simp only [blendedGain,middleGain,logWidthWeight,if_pos (show r ≤ B by linarith),
    if_pos (show 2*r ≤ B by linarith),if_pos (show 2*(2*r) ≤ B by linarith)]

theorem pcc_counts_of_logBlend {B : ℝ} (hb : 0 < B) (h : BlendedLower (logWidthWeight B)) :
    PositiveGapPCC ∧ GLSSCountAsymptotics :=
  h.pcc_counts (logWidthWeight_ge_one hb) (logWidthWeight_scaleEnds hb)

theorem averagedMiddleLower_iff_blend (hf : FujiiArgumentIncrementUpper) :
    AveragedMiddleLower ↔ BlendedLower (fun _ => 1) := by
  rw [← positiveGapPCC_iff_averagedMiddle hf,
    blendedLower_iff_sine (fun _ _ => le_rfl) hf.windowLogBound.scaleEnds]
  exact (sineWindowMoment_iff_positiveGapPCC (shortWindowUpper_of_fujiiArgumentIncrement hf)).symm

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.averagedMiddleLower_iff_blend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms averagedMiddleLower_iff_blend

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.pcc_counts_of_logBlend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_logBlend

end RiemannResearch.Analysis.MontgomeryPositiveGap
