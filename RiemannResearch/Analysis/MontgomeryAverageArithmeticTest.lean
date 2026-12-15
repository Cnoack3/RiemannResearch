import RiemannResearch.Analysis.MontgomeryAverageBlendedTest
import RiemannResearch.Analysis.MontgomeryAverageScaleEnds
import RiemannResearch.Analysis.MontgomeryAveragePrimeMiddle
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryMiddleAverage
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryAveragePrimeChains
import RiemannResearch.Analysis.MontgomeryAverageMiddleFloor
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# One lower bound on adjacent signed prime comparisons

The prime determinant can be integrated before the comparison. The
two discrepancies in the hypothesis are allowed to have opposite signs.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap ActualZeroOrdinate

def primeBlend (T r : ℝ) :=
  averagePrimeMiddle T r + averagePrimeMiddle T (2*r)/4

def actualBlend (T r : ℝ) :=
  middleIntegral T r + middleIntegral T (2*r)/4

def PrimeBlendLower : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    primeBlend T q ≤ actualBlend T q + ε

theorem primeBlend_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => primeBlend T r) atTop (𝓝 (modelIntegral r + modelIntegral (2*r)/4)) :=
  (averagePrimeMiddle_tendsto hr).add
    ((averagePrimeMiddle_tendsto (show 0 < 2*r by positivity)).div_const 4)

theorem primeBlendLower_iff_blend :
    PrimeBlendLower ↔ BlendedLower (fun _ => 1) := by
  constructor
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [h q hq _ (half_pos he),
      (primeBlend_tendsto hr).eventually_const_le (sub_lt_self _ (half_pos he))] with T hx ht
    rw [blendedGain_unit]
    unfold actualBlend at hx
    linarith only [hx,ht]
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    filter_upwards [h q hq _ (half_pos he),
      (primeBlend_tendsto hr).eventually_le_const (lt_add_of_pos_right _ (half_pos he))] with T hx ht
    rw [blendedGain_unit] at hx
    unfold actualBlend
    linarith only [hx,ht]

theorem primeBlendLower_iff_averagedMiddle (hf : FujiiArgumentIncrementUpper) :
    PrimeBlendLower ↔ AveragedMiddleLower :=
  primeBlendLower_iff_blend.trans (averagedMiddleLower_iff_blend hf).symm

theorem pcc_counts_of_primeBlend (hf : FujiiArgumentIncrementUpper) (h : PrimeBlendLower) :
    PositiveGapPCC ∧ ActualZeroCollisionCertificate.GLSSCountAsymptotics :=
  pcc_and_counts_of_averagedMiddle hf ((primeBlendLower_iff_averagedMiddle hf).mp h)

theorem actualBlend_wide_uniform :
    ∃ K : ℝ, 1 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, K ≤ r → 2*r ≤ unfoldedLength T →
      primeBlend T r / (24*K) ≤ actualBlend T r := by
  obtain ⟨K,hk,h⟩ := middleIntegral_wide_uniform
  have hv : Tendsto (fun T => copyIntensity T) atTop (𝓝 1) := tendsto_count_div_mainTerm
  refine ⟨K,hk,?_⟩
  filter_upwards [h,(hv.pow 2).eventually_le_const (by norm_num : (1:ℝ)^2 < 2),
    eventually_gt_atTop (1:ℝ)] with T hu hn ht
  have hp := zero_lt_one.trans hk
  have hs (r : ℝ) (hr : K ≤ r) (hd : r ≤ unfoldedLength T) :
      averagePrimeMiddle T r/(24*K) ≤ middleIntegral T r := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) (hu r hr hd)
    linarith only [averagePrimeMiddle_square ht (hp.le.trans hr),
      mul_le_mul_of_nonneg_right hn (sq_nonneg r)]
  intro r hr hd
  have h1 := hs r hr (by linarith)
  have h2 := hs (2*r) (by linarith) hd
  unfold primeBlend actualBlend
  rw [add_div,div_right_comm _ 4]
  exact add_le_add h1 (div_le_div_of_nonneg_right h2 (by norm_num))

theorem blendShortage_uniform :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 0 < a → ∀ N : ℕ,
      gapWidth a (N+1) ≤ unfoldedLength T →
      ∑ j ∈ Finset.range N, max ((primeBlend T (gapWidth a j) -
        actualBlend T (gapWidth a j))/(gapWidth a j)^2) 0 ≤ K := by
  obtain ⟨K,hk,h⟩ := averagePrimeShortage_uniform
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with T ht
  intro a ha N hn
  have h1 := ht a ha N ((show gapWidth a N ≤ gapWidth a (N+1) by
    rw [gapWidth_succ]
    linarith only [gapWidth_pos ha N]).trans hn)
  have he (j : ℕ) : gapWidth (2*a) j = 2*gapWidth a j := by unfold gapWidth; ring
  have h2 := ht (2*a) (by positivity) N (by rw [he]; rwa [gapWidth_succ] at hn)
  refine le_trans (b := ∑ j ∈ Finset.range N, (averagePrimeShortage T (gapWidth a j) +
    averagePrimeShortage T (gapWidth (2*a) j))/2) ?_ ?_
  · apply Finset.sum_le_sum
    intro j _
    rw [he]
    let r := gapWidth a j
    change max ((primeBlend T r - actualBlend T r)/r^2) 0 ≤
      (averagePrimeShortage T r + averagePrimeShortage T (2*r))/2
    unfold averagePrimeShortage
    apply max_le
    · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
        (add_le_add (le_max_left _ _) (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 2))
      unfold primeBlend actualBlend
      have hr : 0 < r := gapWidth_pos ha j
      field_simp
      ring
    · exact div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num)
  · rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith only [h1,h2]

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.pcc_counts_of_primeBlend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_primeBlend

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.actualBlend_wide_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualBlend_wide_uniform

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.blendShortage_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blendShortage_uniform

end RiemannResearch.Analysis.MontgomeryPrimeTrace
