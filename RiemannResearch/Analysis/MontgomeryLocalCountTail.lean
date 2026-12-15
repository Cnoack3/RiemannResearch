import RiemannResearch.Analysis.MontgomeryLocalCountLayer
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryAverageArithmeticTest
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MicroscopicExponentialRanks
import RiemannResearch.Analysis.MicroscopicRankDilation
import Mathlib.Tactic

/-!
# A one-sided exponential approximation for the prescribed two-width sum

The constants are simultaneous on compact intervals of positive widths.
J counts stop-loss layers and can be fixed independently of the height.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MicroscopicSelbergPrimeTrace

def layerBlend (T r : ℝ) (J : ℕ) :=
  layerMiddle T r J + layerMiddle T (2 * r) J / 4

theorem layerBlend_le {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (J : ℕ) :
    layerBlend T r J ≤ actualBlend T r :=
  add_le_add (layerMiddle_bounds ht hr J).2 (div_le_div_of_nonneg_right
    (layerMiddle_bounds ht (by positivity : 0 < 2 * r) J).2 (by norm_num))

theorem blend_remainder_eq {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (J : ℕ) :
    4 * (actualBlend T r - layerBlend T r J) +
      (unfoldedWindowEnergy T r - layerEnergy T r J) / 2 +
      (unfoldedWindowEnergy T (2 * r) - layerEnergy T (2 * r) J) / 8 =
      observedDilation T r - rankDilation T r J +
        (observedDilation T (2 * r) - rankDilation T (2 * r) J) / 4 := by
  unfold actualBlend layerBlend
  linarith only [layerRemainder_identity ht hr J,
    layerRemainder_identity ht (show 0 < 2 * r by positivity) J]

theorem layerBlend_exponential :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℝ, 0 < Q → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop,
      ∀ r : ℝ, 0 < r → r ≤ Q → ∀ J : ℕ,
        0 ≤ actualBlend T r - layerBlend T r J ∧
        actualBlend T r - layerBlend T r J ≤ A * r * Real.exp (-c * (J:ℝ)) := by
  obtain ⟨c, hc, h⟩ := dilation_rank_tail_exponential
  refine ⟨c, hc, ?_⟩
  intro Q hq
  obtain ⟨C, hC, he⟩ := h (2 * Q) (by positivity)
  refine ⟨3 * C / 8, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1:ℝ)] with T hu ht
  intro r hr hrq J
  refine ⟨sub_nonneg.mpr (layerBlend_le ht hr J), ?_⟩
  linarith only [blend_remainder_eq ht hr J, layerEnergy_le ht r J, layerEnergy_le ht (2 * r) J,
    (hu r hr.le (by linarith) J).2, (hu (2 * r) (by positivity) (by linarith) J).2]

theorem layerBlend_fixed {Q : ℝ} (hQ : 0 < Q) {ε : ℝ} (he : 0 < ε) :
    ∃ J₀ : ℕ, ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 < r → r ≤ Q → ∀ J : ℕ, J₀ ≤ J →
      layerBlend T r J ≤ actualBlend T r ∧ actualBlend T r ≤ layerBlend T r J + ε * r := by
  obtain ⟨c, hc, h⟩ := layerBlend_exponential
  obtain ⟨A, hA, h'⟩ := h Q hQ
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))).const_mul A
  rw [mul_zero] at ht
  obtain ⟨J₀, hJ⟩ := eventually_atTop.mp (ht.eventually_le_const he)
  refine ⟨J₀, ?_⟩
  filter_upwards [h'] with T hu
  intro r hr hrQ J hj
  obtain ⟨hl, hb⟩ := hu r hr hrQ J
  have hs := hJ J hj
  rw [← Real.exp_nat_mul, mul_comm (J:ℝ)] at hs
  exact ⟨sub_nonneg.mp hl, by linarith only [hb, mul_le_mul_of_nonneg_right hs hr.le]⟩

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.layerBlend_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms layerBlend_exponential

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.layerBlend_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms layerBlend_fixed

end RiemannResearch.Analysis.MontgomeryPrimeTrace
