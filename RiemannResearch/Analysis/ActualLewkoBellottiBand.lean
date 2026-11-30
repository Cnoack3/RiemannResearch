/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualLewkoDensity
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import RiemannResearch.Analysis.ActualBellottiCriticalWeight

/-!
# The Lewko right-strip coefficient at the full Bellotti width

The right branch of Lewko's registered density profile has coefficient
3/(2σ), uniformly away from σ = 3/4. Fix b > 3/4 and c > 3/(2b).
It gives a strict exponent margin on a compact shoulder; Huxley gives
a relative coefficient margin near one. Bellotti's fixed-window count
controls the transition to the zero-free edge. These inputs imply a
uniform count at any fixed multiple k of the VK width down to a
constant floor, and a floor-free count when k = c.

Source inputs are the Lewko registry PALOMAR-2026-10-11-000010 v1,
Huxley's uniform estimate, and Bellotti's zero-free region and bounded
edge count (Bull. London Math. Soc. 58 (2026), e70442, Theorem 1.2).
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Beyond a fixed cutoff s where the Huxley coefficient is smaller
than c, the logarithmic cost is paid for by one additional VK width. -/
private theorem huxley_floor_of_margin {s c k : ℝ} (hs : 3 / 4 < s)
    (hc : 3 / (3 * s - 1) < c) (hk : 0 < k)
    (hH : HuxleyDensityHypothesis) (hw : BellottiBoundedEdgeCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc s 1,
      rightInclusiveCount T σ ≤ C * T ^ max 0
        (c * (1 - σ) - k * (1 - bellottiAbscissa T)) := by
  let m := c - 3 / (3 * s - 1)
  have hm : 0 < m := sub_pos.mpr hc
  let M := (k + 1) / m
  have hM : 0 < M := div_pos (by linarith) hm
  have hmM : m * M = k + 1 := by dsimp [M]; field_simp [hm.ne']
  obtain ⟨H, hHp, hh⟩ := hH
  obtain ⟨B, hBp, hb⟩ := hw M hM
  refine ⟨max H B, hHp.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hh, hb, eventually_loglog_le_bellottiWidth 44 (by norm_num),
    eventually_gt_atTop (Real.exp 1)] with T hhT hBT hlog hT
  let L := Real.log T
  let w := 1 - bellottiAbscissa T
  have hTp : 0 < T := (Real.exp_pos _).trans hT
  have hT1 : 1 ≤ T := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hT.le
  have hLp : 0 < L := zero_lt_one.trans
    (by simpa [L] using Real.log_lt_log (Real.exp_pos _) hT)
  have hl : 44 * Real.log L ≤ w * L := (div_le_iff₀ hLp).mp hlog
  intro σ hσ
  by_cases hedge : 1 - M * w ≤ σ
  · have h := (rightInclusiveCount_antitone T hedge).trans hBT
    exact h.trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (hBp.le.trans (le_max_right _ _)) (Real.one_le_rpow hT1 (le_max_left _ _))))
  have hsden : 0 < 3 * s - 1 := by linarith only [hs]
  have hσden : 0 < 3 * σ - 1 := by linarith only [hs, hσ.1]
  have hcoef : 3 / (3 * σ - 1) ≤ 3 / (3 * s - 1) :=
    (div_le_div_iff₀ hσden hsden).mpr (by linarith only [hσ.1])
  let E := 3 * (1 - σ) / (3 * σ - 1)
  have hE : E ≤ (c - m) * (1 - σ) := by
    dsimp [E,m]
    rw [sub_sub_cancel, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hσ.2)
  have hx : M * w ≤ 1 - σ := by linarith only [lt_of_not_ge hedge]
  have hpay := mul_le_mul_of_nonneg_left hx hm.le
  rw [← mul_assoc, hmM] at hpay
  have he := mul_le_mul_of_nonneg_left hE hLp.le
  have hd := mul_le_mul_of_nonneg_left hpay hLp.le
  have hcancel : L * E + Real.log L * 44 ≤ L * (c * (1 - σ) - k * w) := by
    linarith only [he, hd, hl]
  have hcount := hhT σ ⟨hs.le.trans hσ.1, hσ.2⟩
  calc
    _ ≤ H * T ^ E * L ^ (44 : ℝ) := hcount
    _ = H * Real.exp (L * E + Real.log L * 44) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hLp]; ring
    _ ≤ max H B * Real.exp (L * max 0 (c * (1 - σ) - k * w)) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
        (hcancel.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hLp.le)))
        (Real.exp_pos _).le (hHp.le.trans (le_max_left _ _))
    _ = _ := by rw [Real.rpow_def_of_pos hTp]

/-- The positive part permits any fixed width price k over the whole
closed interval [b,1]. Each analytic source is an explicit hypothesis. -/
theorem rightInclusiveCount_lewko_bellotti_floor {b c k : ℝ}
    (hb : b ∈ Ioo (3 / 4 : ℝ) 1) (hc : 3 / (2 * b) < c) (hk : 0 < k)
    (hLw : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hw : BellottiBoundedEdgeCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ C * T ^ max 0
        (c * (1 - σ) - k * (1 - bellottiAbscissa T)) := by
  have hbp : 0 < b := by linarith only [hb.1]
  have hcp : 0 < c := lt_trans (by positivity) hc
  have hthree : 3 / 2 < c := by
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * b)).mp hc
    have hprod := mul_lt_mul_of_pos_left hb.2 hcp
    linarith only [h, hprod]
  have hr : (1 + 3 / c) / 3 < 1 := by
    have h := (div_lt_iff₀ hcp).mpr (show 3 < 2 * c by linarith only [hthree])
    linarith only [h]
  obtain ⟨s, hsm, hs⟩ := exists_between (max_lt hb.2 hr)
  have hbs : b < s := (le_max_left _ _).trans_lt hsm
  have hcut := (le_max_right _ _).trans_lt hsm
  have hcs : 3 / (3 * s - 1) < c := by
    have hd : 0 < 3 * s - 1 := by linarith only [hb.1, hbs]
    apply (div_lt_iff₀ hd).mpr
    have hh := (div_lt_iff₀ hcp).mp (show 3 / c < 3 * s - 1 by linarith only [hcut])
    simpa only [mul_comm] using hh
  let ε := (c - 3 / (2 * b)) * (1 - s) / 2
  have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hc) (sub_pos.mpr hs)) (by norm_num)
  obtain ⟨C, hC, hl⟩ := uniform_lewko_density_away_from_boundary hLw (sub_pos.mpr hb.1) hε
  obtain ⟨B, hB, hf⟩ := huxley_floor_of_margin (hb.1.trans hbs) hcs hk hH hw
  have ht : Tendsto (fun T : ℝ => k * (1 - bellottiAbscissa T)) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_bellottiAbscissa).const_mul k
  refine ⟨max C B, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hf, ht.eventually (Iio_mem_nhds hε), eventually_ge_atTop (2 : ℝ)]
    with T hfT hcost hT
  have hT1 : 1 ≤ T := by linarith
  have hTp : 0 < T := by linarith
  intro σ hσ
  by_cases hmid : σ ≤ s
  · have hgt := hb.1.trans_le hσ.1
    have hcoef : lewkoDensityCoefficient σ = 3 / (2 * σ) := by
      have h1 : ¬ σ ≤ 9 / 13 := by linarith only [hgt]
      have h2 : ¬ σ ≤ 5 / 7 := by linarith only [hgt]
      simp [lewkoDensityCoefficient, h1, h2, not_le.mpr hgt]
    have h := hl σ ⟨by linarith only [hgt], hσ.2⟩ (Or.inr (by linarith only [hσ.1])) T hT
    rw [hcoef] at h
    have hr₁ : 3 / (2 * σ) ≤ 3 / (2 * b) :=
      (div_le_div_iff₀ (by linarith only [hgt]) (by positivity)).mpr (by linarith only [hσ.1])
    have hm₁ := mul_le_mul_of_nonneg_right hr₁ (sub_nonneg.mpr hσ.2)
    have hm₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left hmid 1) (sub_nonneg.mpr hc.le)
    change k * (1 - bellottiAbscissa T) < ε at hcost
    have hεdef : 2 * ε = (c - 3 / (2 * b)) * (1 - s) := by dsimp [ε]; ring
    have hpow : 3 / (2 * σ) * (1 - σ) + ε ≤ c * (1 - σ) - k * (1 - bellottiAbscissa T) := by
      linarith only [hm₁, hm₂, hεdef, hcost]
    exact h.trans (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hT1
      (hpow.trans (le_max_right _ _))) (Real.rpow_nonneg hTp.le _) (hC.le.trans (le_max_left _ _)))
  · exact (hfT σ ⟨(lt_of_not_ge hmid).le, hσ.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hTp.le _))

/-- At k = c the zero-free cap removes the positive part, retaining
the exact coefficient c in front of the full VK width. -/
theorem rightInclusiveCount_lewko_full_bellotti_width {b c : ℝ}
    (hb : b ∈ Ioo (3 / 4 : ℝ) 1) (hc : 3 / (2 * b) < c)
    (hLw : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hw : BellottiBoundedEdgeCount) (hv : BellottiKorobovVinogradovCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc b 1,
      rightInclusiveCount T σ ≤ C * T ^ (c * (bellottiAbscissa T - σ)) := by
  have hbp : 0 < b := by linarith only [hb.1]
  have hcp : 0 < c := lt_trans (by positivity) hc
  obtain ⟨C, hC, hcT⟩ := rightInclusiveCount_lewko_bellotti_floor hb hc hcp hLw hH hw
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcT, hv, eventually_gt_atTop (0 : ℝ)] with T hcount hzero hT
  intro σ hσ
  by_cases h : bellottiAbscissa T ≤ σ
  · change rightInclusiveCount T (bellottiAbscissa T) = 0 at hzero
    exact ((rightInclusiveCount_antitone T h).trans hzero.le).trans (by positivity)
  · have he : c * (1 - σ) - c * (1 - bellottiAbscissa T) = c * (bellottiAbscissa T - σ) := by ring
    simpa only [he, max_eq_right (mul_nonneg hcp.le (sub_nonneg.mpr (lt_of_not_ge h).le))]
      using hcount σ hσ

end RiemannResearch.Analysis.ActualZeroOrdinate
