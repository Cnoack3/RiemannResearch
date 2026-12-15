import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryWidthEnvelopes
import RiemannResearch.Analysis.MontgomeryLocalStopLoss
import RiemannResearch.Analysis.MontgomeryDyadicSurplus
import RiemannResearch.Analysis.MontgomeryAverageArithmeticTest
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryMiddleAverage
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.SineGaussianMoment
import Mathlib.Tactic

/-!
# Where can the comparison at fixed widths actually fail?

Take b = 5/2 and k = 280. The statements excluding the complement of the
displayed error ranges are finite-height results for the actual zeros.
The comparison inside those ranges remains open.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate

theorem modelMiddle_quartic {r : ℝ} (hr : 0 ≤ r) :
    modelIntegral r ≤ 7 * Real.pi^2 / 36 * r^4 := by
  have hi (u : ℝ) (hu : 0 ≤ u) : middleModel u ≤ 7 * Real.pi^2 / 9 * u^3 := by
    let f := fun t : ℝ => 1 - Real.sinc (Real.pi * t)^2
    have hf : Continuous f := by unfold f; fun_prop
    have h₂ : Continuous (fun t : ℝ => Real.pi^2 / 3 * t^2) := by fun_prop
    have ha : middleModel u = ∫ t in u..2 * u, f t := by
      change (∫ t in (0:ℝ)..2 * u, f t) - (∫ t in (0:ℝ)..u, f t) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 u) (hf.intervalIntegrable u (2 * u)), add_sub_cancel_left]
    rw [ha]
    calc
      _ ≤ ∫ t in u..2 * u, Real.pi^2 / 3 * t^2 := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (hf.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
        intro t _
        exact (GaussianGapTests.one_sub_sinc_sq_le (Real.pi * t)).trans_eq (by ring)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        norm_num
        ring
  have hm : Monotone (fun u : ℝ => sineGapMass (2 * u)) :=
    fun _ _ h => sineGapMass_mono (mul_le_mul_of_nonneg_left h (by norm_num))
  have hI : IntervalIntegrable middleModel volume 0 r :=
    hm.intervalIntegrable.sub sineGapMass_mono.intervalIntegrable
  have hC : Continuous (fun u : ℝ => 7 * Real.pi^2 / 9 * u^3) := by fun_prop
  apply (intervalIntegral.integral_mono_on hr hI (hC.intervalIntegrable _ _)
    (fun u h => hi u h.1)).trans_eq
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem modelBlend_quartic {r : ℝ} (hr : 0 ≤ r) :
    modelBlend r ≤ 35 * Real.pi^2 / 36 * r^4 := by
  unfold modelBlend
  linarith only [modelMiddle_quartic hr, modelMiddle_quartic (show 0 ≤ 2 * r by positivity)]

def nextSurplus (T r : ℝ) :=
  2 * surplus windowError T (2 * r) + surplus windowError T (4 * r)

theorem nextSurplus_bounds {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    0 ≤ nextSurplus T r ∧
    8 * windowError T r ≤ nextSurplus T r + 16 * (modelBlend r - actualBlend T r) := by
  unfold nextSurplus surplus
  refine ⟨by positivity, ?_⟩
  linarith only [local_blend_identity ht hr,
    le_max_left (windowError T (2 * r)) 0, le_max_left (windowError T (4 * r)) 0]

theorem blend_actual_nonneg {T r : ℝ} (ht : 1 < T) (hr : 0 < r) : 0 ≤ actualBlend T r :=
  add_nonneg (middleIntegral_nonneg ht hr.le)
    (div_nonneg (middleIntegral_nonneg ht (by positivity)) (by norm_num))

/-- Range of a possible counterexample at a single finite height. -/
def localRange (T r : ℝ) : Prop :=
  actualBlend T r < modelBlend r ∧
    -modelBlend r / 17 < windowError T r ∧ windowError T r < 10 * modelBlend r / 3 ∧
    nextSurplus T r < 32 * modelBlend r / 3

theorem outside_localRange {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (hout : ¬localRange T r) :
    16 * (modelBlend r - actualBlend T r) ≤ stopAllowance (fun _ => 5 / 2) 280 T r := by
  obtain ⟨ha, hb⟩ := nextSurplus_bounds ht hr
  have hn := blend_actual_nonneg ht hr
  have hc : 0 ≤ shortfall windowError T r := le_max_right _ _
  have hd : -windowError T r ≤ shortfall windowError T r := le_max_left _ _
  change _ ≤ (5 / 2 - 1) * nextSurplus T r + (280 - 8) * shortfall windowError T r
  by_contra! h
  apply hout
  unfold localRange
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, hd, hn, h]

theorem outside_localRange_prime {r : ℝ} (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ¬localRange T r →
      16 * (primeBlend T r - actualBlend T r) ≤ stopAllowance (fun _ => 5 / 2) 280 T r + ε := by
  have h : Tendsto (fun T => primeBlend T r) atTop (𝓝 (modelBlend r)) := primeBlend_tendsto hr
  filter_upwards [eventually_gt_atTop (1:ℝ),
    h.eventually_le_const (lt_add_of_pos_right _ (show 0 < ε / 16 by positivity))] with T ht ha
  intro hout
  linarith only [ha, outside_localRange ht hr hout]

theorem pcc_counts_of_localRange (hf : FujiiArgumentIncrementUpper)
    (h : ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      localRange T q → 16 * (primeBlend T q - actualBlend T q) ≤
        stopAllowance (fun _ => 5 / 2) 280 T q + ε) :
    PositiveGapPCC ∧ GLSSCountAsymptotics := by
  apply pcc_counts_of_localStop (b := 5 / 2) (k := 280) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hf
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  filter_upwards [h q hq ε he, outside_localRange_prime hr he] with T hu hv
  exact (em (localRange T q)).elim hu hv

/-- Density alone needs a still smaller range on one chain of widths. -/
def binaryRange (T r : ℝ) : Prop :=
  0 < windowError T r ∧ windowError T r < 10 * modelIntegral r ∧
    middleIntegral T r < modelIntegral r ∧ actualBlend T r < modelBlend r

theorem outside_binaryRange {T r : ℝ} (ht : 1 < T) (hr : 0 < r)
    (hout : ¬binaryRange T r) :
    8 * windowError T r ≤ 5 / 2 * nextSurplus T r := by
  obtain ⟨ha, hb⟩ := nextSurplus_bounds ht hr
  have hc : 2 * windowError T (2 * r) ≤ nextSurplus T r := by
    unfold nextSurplus surplus
    linarith only [le_max_left (windowError T (2 * r)) 0,
      le_max_right (windowError T (4 * r)) 0]
  by_contra! h
  apply hout
  unfold binaryRange
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, h,
    middleIntegral_error ht hr, middleIntegral_nonneg ht hr.le]

theorem counts_of_binaryRange (hf : FujiiArgumentIncrementUpper)
    (h : ∀ r : ℝ, 0 < r → BinaryWidth r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      binaryRange T r → 8 * windowError T r ≤ 5 / 2 * nextSurplus T r + ε) :
    GLSSCountAsymptotics := by
  apply counts_of_binary_surplus (b := 5 / 2) (by norm_num) (by norm_num) hf
  intro r hr hw ε he
  filter_upwards [eventually_gt_atTop (1:ℝ), h r hr hw ε he] with T ht hu
  by_cases hh : binaryRange T r
  · exact hu hh
  exact (outside_binaryRange ht hr hh).trans (le_add_of_nonneg_right he.le)

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.outside_localRange_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outside_localRange_prime

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.pcc_counts_of_localRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_localRange

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.outside_binaryRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outside_binaryRange

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.counts_of_binaryRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms counts_of_binaryRange

end RiemannResearch.Analysis.MontgomeryPrimeTrace
