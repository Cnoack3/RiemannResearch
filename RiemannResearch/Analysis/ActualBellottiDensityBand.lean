/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualBellottiCriticalWeight
import RiemannResearch.Analysis.ActualCriticalFarStrip
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov

/-!
# A slope-two density bound retaining the full zero-free width

For each fixed lower endpoint above 25/32 and any fixed k > 0,
the count is bounded by a constant times T to the positive part of
2(1 - σ) - k (1 - bellottiAbscissa T). At k = 2 the zero-free cap
removes the positive part. The multiplicative saving then becomes
`exp (-2 * (1 - bellottiAbscissa T) * log T)`. The analytic inputs are
the compact-strip density coefficients, Huxley's count, Bellotti's
zero-free cap, and one bounded count from Bellotti, Bull. London Math.
Soc. (2026), Theorem 1.2, DOI 10.1112/blms.70442. Taking a slightly
wider fixed window in that theorem gives the inclusive count below.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- On the Huxley strip a bounded number of zeros near the edge permits
any fixed multiple of the zero-free width in the exponent, down to a
constant floor. -/
private theorem huxley_bellotti_floor (hH : HuxleyDensityHypothesis)
    (hw : BellottiBoundedEdgeCount) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (7 / 8 : ℝ) 1,
      rightInclusiveCount T σ ≤ C * T ^ max 0
        (2 * (1 - σ) - k * (1 - bellottiAbscissa T)) := by
  obtain ⟨C, hC, hc⟩ := hH
  let M := (13 / 2 : ℝ) * (k + 1)
  obtain ⟨B, hB, hb⟩ := hw M (by dsimp [M]; positivity)
  refine ⟨max C B, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hc, hb, eventually_loglog_le_bellottiWidth 44 (by norm_num),
    eventually_gt_atTop (Real.exp 1)] with T hcount hband hlog hT
  let L := Real.log T
  let w := 1 - bellottiAbscissa T
  have hp : 0 < T := (Real.exp_pos _).trans hT
  have h1 : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hT.le
  have hL : 0 < L := zero_lt_one.trans
    (by simpa [L] using Real.log_lt_log (Real.exp_pos _) hT)
  have hl : 44 * Real.log L ≤ w * L := (div_le_iff₀ hL).mp hlog
  intro σ hσ
  by_cases hn : 1 - M * w ≤ σ
  · have h := (rightInclusiveCount_antitone T hn).trans hband
    exact h.trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (hB.le.trans (le_max_right _ _)) (Real.one_le_rpow h1 (le_max_left _ _))))
  let E := 3 * (1 - σ) / (3 * σ - 1)
  have hm := (huxley_critical_weight_margin (σ₀ := (7 / 8 : ℝ)) (by norm_num)).2 σ hσ
  norm_num at hm
  have hE : E ≤ (2 - 2 / 13) * (1 - σ) := by dsimp [E]; linarith only [hm]
  have hdist : M * w ≤ 1 - σ := by linarith only [lt_of_not_ge hn]
  have h₁ := mul_le_mul_of_nonneg_left hE hL.le
  have h₂ := mul_le_mul_of_nonneg_left hdist hL.le
  dsimp [M] at h₂
  have hcancel : L * E + Real.log L * 44 ≤ L * (2 * (1 - σ) - k * w) := by
    linarith only [hl, h₁, h₂]
  have hs := hcount σ ⟨by linarith only [hσ.1], hσ.2⟩
  calc
    _ ≤ C * T ^ E * L ^ (44 : ℝ) := hs
    _ = C * Real.exp (L * E + Real.log L * 44) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hL]; ring
    _ ≤ max C B * Real.exp (L * max 0 (2 * (1 - σ) - k * w)) :=
      mul_le_mul (le_max_left _ _)
        (Real.exp_le_exp.mpr (hcancel.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hL.le)))
        (Real.exp_pos _).le (hC.le.trans (le_max_left _ _))
    _ = _ := by rw [Real.rpow_def_of_pos hp]

/-- For each fixed k the floor permits a gain of k VK widths, uniformly
from b > 25/32 to the edge. All published count estimates appear as
hypotheses. This conclusion only needs boundedness in one fixed window. -/
theorem rightInclusiveCount_bellotti_floor {b k : ℝ} (hb : 25 / 32 < b) (hk : 0 < k)
    (hD : TaoBourgainFarDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hw : BellottiBoundedEdgeCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ C * T ^ max 0
        (2 * (1 - σ) - k * (1 - bellottiAbscissa T)) := by
  let lo := min b (7 / 8)
  have hlo : 25 / 32 < lo := lt_min hb (by norm_num)
  have hhi : lo ≤ 7 / 8 := min_le_right _ _
  let E := farWeightedExcessBudget lo (7 / 8)
  have hE : E < 0 := max_lt (farWeightedExcess_negative hlo hhi)
    (farWeightedExcess_negative (hlo.trans_le hhi) le_rfl)
  obtain ⟨C, hC, hc⟩ := weighted_compact_count_of_farDensity hD hlo hhi le_rfl
    (show 0 < -E / 2 by linarith)
  obtain ⟨B, hB, hf⟩ := huxley_bellotti_floor hH hw hk
  have hlim : Tendsto (fun T : ℝ => k * (1 - bellottiAbscissa T)) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_bellottiAbscissa).const_mul k
  refine ⟨max C B, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hc, hf, hlim.eventually (Iio_mem_nhds (show 0 < -E / 2 by linarith)),
    eventually_ge_atTop (1 : ℝ)] with T hcT hfT hlimT hT
  have hp := zero_lt_one.trans_le hT
  intro σ hσ
  by_cases hs : σ ≤ 7 / 8
  · have h := hcT σ ⟨(min_le_left _ _).trans hσ.1, hs⟩
    change k * (1 - bellottiAbscissa T) < -E / 2 at hlimT
    have hm := le_max_right (0 : ℝ) (2 * (1 - σ) - k * (1 - bellottiAbscissa T))
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp (2 * (σ - 1 / 2)))
    calc
      _ ≤ C * T ^ (1 + E + -E / 2) := h
      _ ≤ max C B * T ^ (max 0 (2 * (1 - σ) - k * (1 - bellottiAbscissa T)) +
            2 * (σ - 1 / 2)) :=
        mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hT (by linarith only [hm, hlimT]))
          (Real.rpow_nonneg hp.le _) (hC.le.trans (le_max_left _ _))
      _ = _ := by rw [Real.rpow_add hp]; ring
  · exact (hfT σ ⟨(lt_of_not_ge hs).le, hσ.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _))

/-- At k = 2 the count vanishes wherever the floor could weaken the
estimate. This recovers the full VK width with no logarithmic prefactor. -/
theorem rightInclusiveCount_full_bellotti_width {b : ℝ} (hb : 25 / 32 < b)
    (hD : TaoBourgainFarDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hv : BellottiKorobovVinogradovCount) (hw : BellottiBoundedEdgeCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ C * T ^ (2 * (bellottiAbscissa T - σ)) := by
  obtain ⟨C, hC, hc⟩ := rightInclusiveCount_bellotti_floor (k := 2) hb (by norm_num) hD hH hw
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, hv, eventually_gt_atTop (0 : ℝ)] with T hcount hzero hT
  intro σ hσ
  by_cases h : bellottiAbscissa T ≤ σ
  · change rightInclusiveCount T (bellottiAbscissa T) = 0 at hzero
    exact ((rightInclusiveCount_antitone T h).trans hzero.le).trans (by positivity)
  · have he : 2 * (1 - σ) - 2 * (1 - bellottiAbscissa T) = 2 * (bellottiAbscissa T - σ) := by ring
    simpa only [he, max_eq_right (show 0 ≤ 2 * (bellottiAbscissa T - σ) by linarith only [lt_of_not_ge h])]
      using hcount σ hσ

end RiemannResearch.Analysis.ActualZeroOrdinate
