import RiemannResearch.Analysis.MontgomeryLocalErrorRange
import RiemannResearch.Analysis.MontgomeryLocalStopLoss
import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryWidthEnvelopes
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryAverageArithmeticTest
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Tactic

/-!
# Single middle integrals and the remaining signed stop-loss comparison

The choice 21/20 and 63/4 leaves two explicit nonnegative margins for the
coefficients 5/2 and 280. Both signed increments are kept until the last
estimate. The inside-range arithmetic estimate remains open.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- Defect of the single middle integral at one width. -/
def middleDefect (T r : ℝ) :=
  4 * (modelIntegral r - middleIntegral T r) -
    19 / 20 * surplus windowError T r - 55 / 4 * shortfall windowError T r

def upCost (T r : ℝ) :=
  21 / 20 * surplus windowError T r - surplus windowError T (2 * r)

def downCost (T r : ℝ) :=
  shortfall windowError T (2 * r) - 63 / 4 * shortfall windowError T r

theorem middleDefect_eq {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    middleDefect T r = upCost T r + downCost T r := by
  unfold middleDefect upCost downCost
  linarith only [middleIntegral_error ht hr, split_error windowError T r,
    split_error windowError T (2 * r)]

/-- The two costs have the same weak sign, even at sign changes of the error. -/
theorem costs_same_sign (T r : ℝ) :
    (0 ≤ upCost T r ∧ 0 ≤ downCost T r) ∨ (upCost T r ≤ 0 ∧ downCost T r ≤ 0) := by
  unfold upCost downCost surplus shortfall
  rcases le_total (windowError T r) 0 with h|h <;>
    rcases le_total (windowError T (2 * r)) 0 with g|g <;> grind

def stopMargin (T r : ℝ) :=
  surplus windowError T r / 160 + 7 / 16 * shortfall windowError T r

def stopExcess (T r : ℝ) :=
  16 * (primeBlend T r - actualBlend T r) - stopAllowance (fun _ => 5 / 2) 280 T r

/-- Exact factorization with the original prime error intact. -/
theorem stopExcess_eq {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    stopExcess T r = 16 * (primeBlend T r - modelBlend r) +
      (61/8 * upCost T r + 71/4 * downCost T r) +
      (5/2 * upCost T (2*r) + downCost T (2*r)) - stopMargin T r := by
  unfold stopExcess
  rw [local_stop_identity _ _ ht hr]
  unfold upCost downCost stopMargin
  rw [show 2 * (2 * r) = 4 * r by ring]
  ring

/-- Negative defects are credited before any absolute estimate is taken. -/
def signedMiddleCost (T r : ℝ) :=
  max (61/8 * middleDefect T r) (71/4 * middleDefect T r) +
  max (middleDefect T (2*r)) (5/2 * middleDefect T (2*r))

theorem stopExcess_le {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    stopExcess T r ≤ 16 * (primeBlend T r - modelBlend r) +
      signedMiddleCost T r - stopMargin T r := by
  rw [stopExcess_eq ht hr]
  unfold signedMiddleCost
  rw [middleDefect_eq ht hr, middleDefect_eq ht (show 0 < 2*r by positivity)]
  have ha : 61/8 * upCost T r + 71/4 * downCost T r ≤
      max (61/8 * (upCost T r + downCost T r)) (71/4 * (upCost T r + downCost T r)) := by
    rcases costs_same_sign T r with h|h
    · exact le_max_of_le_right (by linarith only [h.1])
    · exact le_max_of_le_left (by linarith only [h.2])
  have hb : 5/2 * upCost T (2*r) + downCost T (2*r) ≤
      max (upCost T (2*r) + downCost T (2*r)) (5/2 * (upCost T (2*r) + downCost T (2*r))) := by
    rcases costs_same_sign T (2*r) with h|h
    · exact le_max_of_le_right (by linarith only [h.2])
    · exact le_max_of_le_left (by linarith only [h.1])
  linarith only [ha, hb]

/-- Cauchy-Schwarz with the actual boundary correction and actual intensity. -/
def floorLoss (T r : ℝ) :=
  max (sineWindowEnergy r - copyIntensity T ^ 2 / (1 + r / unfoldedLength T) * r^2) 0

theorem shortfall_le_floorLoss {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    shortfall windowError T r ≤ floorLoss T r := by
  have he := windowRatio_floor ht hr
  rw [windowRatio, le_div_iff₀ (sq_pos_of_pos hr)] at he
  unfold shortfall windowError floorLoss
  exact max_le_max (by linarith only [he]) le_rfl

def tightStopRange (T r : ℝ) : Prop :=
  localRange T r ∧ stopMargin T r < signedMiddleCost T r ∧
    5/2 * nextSurplus T r + 280 * shortfall windowError T r <
      8 * surplus windowError T r + 2 * floorLoss T (2*r) + floorLoss T (4*r)

theorem outside_tightStopRange {T r : ℝ} (ht : 1 < T) (hr : 0 < r)
    (hout : ¬tightStopRange T r) :
    stopExcess T r ≤ 16 * (primeBlend T r - modelBlend r) := by
  by_contra! h
  apply hout
  refine ⟨?_, ?_, ?_⟩
  · by_contra hx
    unfold stopExcess at h
    linarith only [outside_localRange ht hr hx, h]
  · linarith only [stopExcess_le ht hr, h]
  · unfold stopExcess at h
    rw [local_stop_identity _ _ ht hr] at h
    unfold nextSurplus
    linarith only [h, shortfall_le_floorLoss ht (show 0 < 2*r by positivity),
      shortfall_le_floorLoss ht (show 0 < 4*r by positivity)]

def TightStopTest : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    tightStopRange T q → stopExcess T q ≤ ε

theorem tightStopTest_iff_local :
    TightStopTest ↔ LocalStopLower (fun _ => 5 / 2) 280 := by
  constructor
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hm : Tendsto (fun T => primeBlend T q) atTop (𝓝 (modelBlend q)) :=
      primeBlend_tendsto hr
    filter_upwards [eventually_gt_atTop (1:ℝ), h q hq ε he,
      hm.eventually_le_const (lt_add_of_pos_right _ (show 0 < ε / 16 by positivity))]
      with T ht hh hp
    have hu : stopExcess T q ≤ ε := by
      by_cases hx : tightStopRange T q
      · exact hh hx
      linarith only [outside_tightStopRange ht hr hx, hp]
    unfold stopExcess at hu
    linarith only [hu]
  · intro h q hq ε he
    filter_upwards [h q hq ε he] with T hh
    intro _
    unfold stopExcess
    linarith only [hh]

/-- Only one observed middle integral occurs in the new arithmetic test. -/
def middleRange (T r : ℝ) : Prop :=
  middleIntegral T r < modelIntegral r ∧
  -16 * modelIntegral r / 55 < windowError T r ∧
  windowError T r < 80 * modelIntegral r / 19

theorem outside_middleRange {T r : ℝ} (ht : 1 < T) (hr : 0 < r)
    (hout : ¬middleRange T r) : middleDefect T r ≤ 0 := by
  by_contra! h
  apply hout
  unfold middleDefect surplus shortfall at h
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h, middleIntegral_nonneg ht hr.le,
    le_max_right (windowError T r) 0, le_max_right (-windowError T r) 0,
    le_max_left (windowError T r) 0, le_max_left (-windowError T r) 0]

def SingleMiddleTest : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    middleRange T q → middleDefect T q ≤ ε

theorem SingleMiddleTest.bound (h : SingleMiddleTest) (q : ℚ) (hq : 0 < q)
    (δ : ℝ) (hd : 0 < δ) : ∀ᶠ T : ℝ in atTop, middleDefect T q ≤ δ := by
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  filter_upwards [eventually_gt_atTop (1:ℝ), h q hq δ hd] with T ht hu
  by_cases hx : middleRange T q
  · exact hu hx
  exact (outside_middleRange ht hr hx).trans hd.le

theorem SingleMiddleTest.localStop (h : SingleMiddleTest) :
    LocalStopLower (fun _ => 5 / 2) 280 := by
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  have hm : Tendsto (fun T => primeBlend T q) atTop (𝓝 (modelBlend q)) :=
    primeBlend_tendsto hr
  have h₂ := h.bound (2*q) (by positivity) (ε/64) (by positivity)
  push_cast at h₂
  filter_upwards [eventually_gt_atTop (1:ℝ), h.bound q hq (ε/64) (by positivity), h₂,
    hm.eventually_le_const (lt_add_of_pos_right _ (show 0 < ε / 32 by positivity))]
    with T ht ha hb hp
  have hc : signedMiddleCost T q ≤ 81/4 * (ε/64) := by
    unfold signedMiddleCost
    rw [max_def, max_def]
    split_ifs <;> linarith only [ha,hb,he]
  have hs : 0 ≤ stopMargin T q := by unfold stopMargin surplus shortfall; positivity
  have hh := stopExcess_le ht hr
  unfold stopExcess at hh
  linarith only [hh, hc, hs, hp, he]

theorem pcc_counts_of_singleMiddle (hf : FujiiArgumentIncrementUpper) (h : SingleMiddleTest) :
    PositiveGapPCC ∧ GLSSCountAsymptotics :=
  pcc_counts_of_localStop (b := 5 / 2) (k := 280) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf h.localStop

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.stopExcess_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stopExcess_eq

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.stopExcess_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stopExcess_le

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.outside_tightStopRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outside_tightStopRange

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.tightStopTest_iff_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tightStopTest_iff_local

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.outside_middleRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outside_middleRange

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.SingleMiddleTest.localStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SingleMiddleTest.localStop

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.pcc_counts_of_singleMiddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_singleMiddle

end RiemannResearch.Analysis.MontgomeryPrimeTrace
