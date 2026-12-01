/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualLewkoDensity
import RiemannResearch.Analysis.ActualHuxleyKorobovVinogradov
import Mathlib.Tactic.Linarith

/-!
# Logarithmic savings for inclusive counts on a closed right strip

Lewko's registered right branch (PALOMAR-2026-10-11-000010 v1) gives the
compact-strip input. Cook, *On the occurrence of large gaps between prime
numbers*, Lemma 3, states Huxley's density estimate with the 44th power of
the logarithm. Bellotti, *Explicit bounds for the Riemann zeta function and
a new zero-free region*, Theorem 1.3, supplies the Vinogradov–Korobov input.

The split at `s = (1 + 2a)/3` makes the Huxley coefficient at `s` equal to
the Lewko coefficient at `a`. A strict increase of that coefficient absorbs
both the 44th power and any prescribed saving, up to the closed endpoint.
-/

noncomputable section
open Filter Set

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Combine the two density estimates with a single logarithmic cost.
The strict coefficient margin covers Lewko's additive epsilon on the compact part. -/
private theorem rightStrip_count_with_log_cost {a d : ℝ}
    (ha : a ∈ Ioo (3 / 4 : ℝ) 1) (hd : 3 / (2 * a) < d)
    (hL : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc a 1,
      rightInclusiveCount T σ ≤ C * T ^ (d * (1 - σ)) * (Real.log T) ^ (44 : ℝ) := by
  let s := (1 + 2 * a) / 3
  have hs : s < 1 := by dsimp [s]; linarith only [ha.2]
  have ha₂ : 0 < 2 * a := by linarith only [ha.1]
  let ε := (d - 3 / (2 * a)) * (1 - s)
  have hε : 0 < ε := mul_pos (sub_pos.mpr hd) (sub_pos.mpr hs)
  obtain ⟨U, hU, hu⟩ := uniform_lewko_density_away_from_boundary hL (sub_pos.mpr ha.1) hε
  obtain ⟨V, hV, hv⟩ := hH
  refine ⟨max U V, hU.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hv, eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hHux hT hlog
  have hT₁ : 1 ≤ T := by linarith only [hT]
  have hT₀ := zero_lt_one.trans_le hT₁
  intro σ hσ
  have hσ₀ := ha.1.trans_le hσ.1
  have hδ := sub_nonneg.mpr hσ.2
  by_cases hcut : σ ≤ s
  · have hcoef : lewkoDensityCoefficient σ = 3 / (2 * σ) := by
      simp [lewkoDensityCoefficient, show ¬ σ ≤ 9 / 13 by linarith only [hσ₀],
        show ¬ σ ≤ 5 / 7 by linarith only [hσ₀], not_le.mpr hσ₀]
    have hr : 3 / (2 * σ) ≤ 3 / (2 * a) :=
      (div_le_div_iff₀ (by linarith only [hσ₀]) ha₂).mpr (by linarith only [hσ.1])
    have he := mul_le_mul_of_nonneg_left (sub_le_sub_left hcut 1) (sub_nonneg.mpr hd.le)
    have hpow : lewkoDensityCoefficient σ * (1 - σ) + ε ≤ d * (1 - σ) := by
      rw [hcoef]
      dsimp [ε]
      linarith only [mul_le_mul_of_nonneg_right hr hδ, he]
    have hcount := hu σ ⟨by linarith only [hσ₀], hσ.2⟩
      (Or.inr (by linarith only [hσ.1])) T hT
    exact hcount.trans ((mul_le_mul (le_max_left U V)
      (Real.rpow_le_rpow_of_exponent_le hT₁ hpow) (Real.rpow_nonneg hT₀.le _)
      (hU.le.trans (le_max_left _ _))).trans (le_mul_of_one_le_right
      (mul_nonneg (hU.le.trans (le_max_left _ _)) (Real.rpow_nonneg hT₀.le _))
      (Real.one_le_rpow hlog (by norm_num))))
  · have hden : 2 * a ≤ 3 * σ - 1 := by
      have h := (lt_of_not_ge hcut).le
      dsimp [s] at h
      linarith only [h]
    have hr : 3 / (3 * σ - 1) ≤ 3 / (2 * a) :=
      (div_le_div_iff₀ (ha₂.trans_le hden) ha₂).mpr (by linarith only [hden])
    have he := mul_le_mul_of_nonneg_right (hr.trans hd.le) hδ
    rw [div_mul_eq_mul_div] at he
    exact (hHux σ ⟨hσ₀.le, hσ.2⟩).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right U V) (Real.rpow_le_rpow_of_exponent_le hT₁ he)
        (Real.rpow_nonneg hT₀.le _) (hV.le.trans (le_max_right _ _)))
      (Real.rpow_nonneg (zero_le_one.trans hlog) _))

/-- Any fixed logarithmic saving holds uniformly on the closed strip. One
constant works for every saving exponent; the height threshold may depend on it. -/
theorem rightInclusiveCount_rightStrip_logSaving {a c : ℝ}
    (ha : a ∈ Ioo (3 / 4 : ℝ) 1) (hc : 3 / (2 * a) < c)
    (hL : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hVK : BellottiKorobovVinogradovCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 ≤ B → ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc a 1,
      rightInclusiveCount T σ ≤ C * T ^ (c * (1 - σ)) * (Real.log T) ^ (-B) := by
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  obtain ⟨C, hC, hcount⟩ := rightStrip_count_with_log_cost ha hd hL hH
  refine ⟨C, hC, ?_⟩
  intro B hB
  let D := (44 + B) / (c - d)
  have hcd := sub_pos.mpr hdc
  have hD : 0 < D := div_pos (by linarith only [hB]) hcd
  have hbudget : (c - d) * D = 44 + B := by dsimp [D]; field_simp [hcd.ne']
  filter_upwards [hcount, eventually_no_zeros_in_loglog_strip hVK D hD,
    eventually_gt_atTop (1 : ℝ)] with T hcT hzT hT
  have hTp := zero_lt_one.trans hT
  have hLpos := Real.log_pos hT
  intro σ hσ
  by_cases hz : 1 - D * Real.log (Real.log T) / Real.log T ≤ σ
  · exact ((rightInclusiveCount_antitone T hz).trans hzT.le).trans (by positivity)
  have hdist : D * Real.log (Real.log T) ≤ (1 - σ) * Real.log T :=
    (div_le_iff₀ hLpos).mp (by linarith only [lt_of_not_ge hz])
  have hpay := mul_le_mul_of_nonneg_left hdist hcd.le
  rw [← mul_assoc, hbudget] at hpay
  have hexp : Real.log T * (d * (1 - σ)) + Real.log (Real.log T) * 44 ≤
      Real.log T * (c * (1 - σ)) + Real.log (Real.log T) * (-B) := by
    linarith only [hpay]
  calc
    _ ≤ C * T ^ (d * (1 - σ)) * (Real.log T) ^ (44 : ℝ) := hcT σ hσ
    _ = C * Real.exp (Real.log T * (d * (1 - σ)) + Real.log (Real.log T) * 44) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hLpos, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC.le
    _ = _ := by
      rw [Real.exp_add, Real.rpow_def_of_pos hTp, Real.rpow_def_of_pos hLpos, mul_assoc]

/-- At slope two, the coefficient margin is positive for every fixed a > 3/4. -/
theorem rightInclusiveCount_slopeTwo_logSaving {a : ℝ} (ha : a ∈ Ioo (3 / 4 : ℝ) 1)
    (hL : LewkoDensityHypothesis) (hH : HuxleyDensityHypothesis)
    (hVK : BellottiKorobovVinogradovCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 ≤ B → ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc a 1,
      rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ)) * (Real.log T) ^ (-B) := by
  apply rightInclusiveCount_rightStrip_logSaving ha _ hL hH hVK
  exact (div_lt_iff₀ (by linarith only [ha.1] : 0 < 2 * a)).mpr (by linarith only [ha.1])

end RiemannResearch.Analysis.ActualZeroOrdinate
