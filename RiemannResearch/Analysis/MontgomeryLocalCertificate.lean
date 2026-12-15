import RiemannResearch.Analysis.MontgomeryLocalCountLayer
import RiemannResearch.Analysis.MontgomeryStopLossTransfer
import RiemannResearch.Analysis.MicroscopicExponentialRanks
import RiemannResearch.Analysis.MicroscopicRankDilation
import RiemannResearch.Analysis.MontgomeryLocalCountTail
import RiemannResearch.Analysis.MontgomeryLocalStopLoss
import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryWidthEnvelopes
import RiemannResearch.Analysis.MontgomeryAverageArithmeticTest
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryMiddleFujii
import Mathlib.Tactic

/-!
# Prescribed-width lower tests with finitely many occupancy levels

The truncation belongs only to the lower side. It can be fixed after the
tolerance and width are known, before the height is quantified.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate

def LayerStopLower (b : ℝ → ℝ) (k : ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ᶠ T : ℝ in atTop,
    16 * (primeBlend T q - layerBlend T q J) ≤ stopAllowance b k T q + ε

theorem layerStopLower_iff_local (b : ℝ → ℝ) (k : ℝ) :
    LayerStopLower b k ↔ LocalStopLower b k := by
  constructor
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    obtain ⟨J, hJ⟩ := h q hq ε he
    filter_upwards [hJ, eventually_gt_atTop (1:ℝ)] with T hu ht
    linarith only [hu, layerBlend_le ht hr J]
  · intro h q hq ε he
    have hr : (0:ℝ) < q := by exact_mod_cast hq
    obtain ⟨J, hJ⟩ := layerBlend_fixed hr (show 0 < ε / 32 / q by positivity)
    refine ⟨J, ?_⟩
    filter_upwards [hJ, h q hq _ (half_pos he)] with T hu ht
    have hv := (hu q hr le_rfl J le_rfl).2
    rw [div_mul_cancel₀ _ hr.ne'] at hv
    linarith only [ht, hv]

theorem layerStopLower_iff_sine {b k : ℝ} (hb : 0 ≤ b) (hb' : 3 * b < 8)
    (hk : 0 ≤ k) (hk' : k < 288) (hf : FujiiArgumentIncrementUpper) :
    LayerStopLower (fun _ => b) k ↔ SineWindowMoment := by
  obtain ⟨W, d, hc⟩ := log_control hf.windowLogBound hb hb'
  exact (layerStopLower_iff_local _ _).trans (localStopLower_iff_sine hc hk hk')

/-- The stop-loss weights themselves can also be formed from a truncated
population, at any divergent schedule, however slow. -/
theorem layerEnergy_error_limit {J : ℝ → ℕ} (hj : Tendsto J atTop atTop)
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun T => unfoldedWindowEnergy T r - layerEnergy T r (J T)) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := dilation_rank_tail_exponential
  obtain ⟨C, _, hu⟩ := h r hr
  have hv := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))).comp hj).const_mul (2 * C * r)
  rw [mul_zero] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    exact sub_nonneg.mpr (layerEnergy_le ht _ _)
  · filter_upwards [hu, eventually_gt_atTop (1:ℝ)] with T hb ht
    change _ ≤ 2 * C * r * (Real.exp (-c))^(J T)
    rw [← Real.exp_nat_mul, mul_comm (J T:ℝ)]
    linarith only [(hb r hr.le le_rfl (J T)).2, layerRemainder_identity ht hr (J T),
      (layerMiddle_bounds ht hr (J T)).2]

theorem localStopLower_iff_layerBalance {J : ℝ → ℕ} (hj : Tendsto J atTop atTop)
    (b : ℝ → ℝ) (k : ℝ) :
    LocalStopLower b k ↔ Balance
      (fun T r => layerEnergy T r (J T) - sineWindowEnergy r) b k := by
  rw [localStopLower_iff_balance]
  apply balance_iff_of_sub_limit
  intro r hr
  simp only [windowError, sub_sub_sub_cancel_right]
  exact layerEnergy_error_limit hj r hr

theorem pcc_counts_of_layerStop {b k : ℝ} (hb : 0 ≤ b) (hb' : 3 * b < 8)
    (hk : 0 ≤ k) (hk' : k < 288) (hf : FujiiArgumentIncrementUpper)
    (h : LayerStopLower (fun _ => b) k) :
    PositiveGapPCC ∧ GLSSCountAsymptotics :=
  pcc_counts_of_localStop hb hb' hk hk' hf ((layerStopLower_iff_local _ _).mp h)

end RiemannResearch.Analysis.MontgomeryPrimeTrace
