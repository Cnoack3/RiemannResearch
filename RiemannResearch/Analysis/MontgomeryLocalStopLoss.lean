import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryWidthEnvelopes
import RiemannResearch.Analysis.MontgomeryAverageArithmeticTest
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryAverageBlendedTest
import RiemannResearch.Analysis.MontgomeryAverageScaleEnds
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.GLSSZeroCounts
import Mathlib.Tactic

/-!
# Localizing the signed lower comparison to two fixed widths

The two stop-loss allowances are attached to the observed second moment
relative to the sine prediction. Both coefficients are free in an open
range. The arithmetic inequality at prescribed widths remains a hypothesis.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate

def modelBlend (r : ℝ) := modelIntegral r + modelIntegral (2 * r) / 4

def stopAllowance (b : ℝ → ℝ) (k T r : ℝ) :=
  (b r - 1) * (2 * surplus windowError T (2 * r) + surplus windowError T (4 * r)) +
    (k - 8) * shortfall windowError T r

theorem stopAllowance_nonneg {b : ℝ → ℝ} {k r : ℝ} (hb : 1 ≤ b r) (hk : 8 ≤ k) (T : ℝ) :
    0 ≤ stopAllowance b k T r := by
  unfold stopAllowance surplus shortfall
  have := sub_nonneg.mpr hb
  have := sub_nonneg.mpr hk
  positivity

/-- All three error terms are retained, including the equal-ordinate contribution. -/
theorem local_blend_identity {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    16 * (modelBlend r - actualBlend T r) =
      8 * windowError T r - 2 * windowError T (2 * r) - windowError T (4 * r) := by
  have h₂ := middleIntegral_error ht (show 0 < 2 * r by positivity)
  rw [show 2 * (2 * r) = 4 * r by ring] at h₂
  unfold modelBlend actualBlend
  linarith only [middleIntegral_error ht hr, h₂]

theorem local_stop_identity (b : ℝ → ℝ) (k : ℝ) {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    16 * (primeBlend T r - actualBlend T r) - stopAllowance b k T r =
    16 * (primeBlend T r - modelBlend r) +
      (8 * surplus windowError T r + 2 * shortfall windowError T (2 * r) +
        shortfall windowError T (4 * r)) -
      (b r * (2 * surplus windowError T (2 * r) + surplus windowError T (4 * r)) +
        k * shortfall windowError T r) := by
  unfold stopAllowance
  linarith only [local_blend_identity ht hr, split_error windowError T r,
    split_error windowError T (2 * r), split_error windowError T (4 * r)]

def LocalStopLower (b : ℝ → ℝ) (k : ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    16 * (primeBlend T q - actualBlend T q) ≤ stopAllowance b k T q + ε

theorem primeBlendLower_stop {b : ℝ → ℝ} {k : ℝ} (hb : ∀ r : ℝ, 0 < r → 1 ≤ b r)
    (hk : 8 ≤ k) (h : PrimeBlendLower) : LocalStopLower b k := by
  intro q hq ε he
  have hr : (0:ℝ) < q := by exact_mod_cast hq
  filter_upwards [h q hq (ε / 16) (by positivity)] with T ht
  linarith only [ht, stopAllowance_nonneg (hb _ hr) hk T]

theorem localStopLower_iff_balance (b : ℝ → ℝ) (k : ℝ) :
    LocalStopLower b k ↔ Balance windowError b k := by
  constructor
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hh : Tendsto (fun T => primeBlend T q) atTop (𝓝 (modelBlend q)) := primeBlend_tendsto hr
    filter_upwards [eventually_gt_atTop (1:ℝ), h q hq _ (half_pos he),
      hh.eventually_const_le (sub_lt_self _ (show 0 < ε / 32 by positivity))]
      with T ht hs hv
    linarith only [hs, hv, local_stop_identity b k ht hr]
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    have hh : Tendsto (fun T => primeBlend T q) atTop (𝓝 (modelBlend q)) := primeBlend_tendsto hr
    filter_upwards [eventually_gt_atTop (1:ℝ), h q hq _ (half_pos he),
      hh.eventually_le_const (lt_add_of_pos_right _ (show 0 < ε / 32 by positivity))]
      with T ht hs hv
    linarith only [hs, hv, local_stop_identity b k ht hr]

theorem localStopLower_iff_sine {b W : ℝ → ℝ} {k d : ℝ}
    (hc : UpperControl windowError b W d) (hk : 0 ≤ k) (hk' : k < 288) :
    LocalStopLower b k ↔ SineWindowMoment := by
  rw [localStopLower_iff_balance]
  constructor
  · intro h
    apply sineWindowMoment_of_rational
    intro q hq
    have ht := (h.limit hc windowError_quartic hk hk' q hq).add_const (sineWindowEnergy q)
    simpa only [windowError, sub_add_cancel, zero_add] using ht
  · intro h
    apply balance_of_limit
    intro q hq
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    simpa only [windowError, sub_self] using (h q hr).sub_const (sineWindowEnergy q)

theorem pcc_counts_of_localStop {b k : ℝ} (hb : 0 ≤ b) (hb' : 3 * b < 8)
    (hk : 0 ≤ k) (hk' : k < 288) (hf : FujiiArgumentIncrementUpper)
    (h : LocalStopLower (fun _ => b) k) :
    PositiveGapPCC ∧ GLSSCountAsymptotics := by
  obtain ⟨W, d, hc⟩ := log_control hf.windowLogBound hb hb'
  have hs := (localStopLower_iff_sine hc hk hk').mp h
  exact ((blendedLower_iff_sine (fun _ _ => le_rfl) hf.windowLogBound.scaleEnds).mpr hs).pcc_counts
    (fun _ _ => le_rfl) hf.windowLogBound.scaleEnds

theorem pcc_counts_of_tailStop {B b k : ℝ} (hb : 0 ≤ b) (hb' : 3 * b < 8)
    (hk : 0 ≤ k) (hk' : k < 288) (h : LocalStopLower (tailCoefficient B b) k) :
    PositiveGapPCC ∧ GLSSCountAsymptotics := by
  obtain ⟨W, d, hc⟩ := tail_control B hb hb'
  have hs := (localStopLower_iff_sine hc hk hk').mp h
  exact pcc_counts_of_logBlend one_pos ((blendedLower_iff_sine
    (logWidthWeight_ge_one one_pos) (logWidthWeight_scaleEnds one_pos)).mpr hs)

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.pcc_counts_of_localStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_localStop

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.pcc_counts_of_tailStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_tailStop

end RiemannResearch.Analysis.MontgomeryPrimeTrace
