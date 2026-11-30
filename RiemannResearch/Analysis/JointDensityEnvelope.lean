/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualLewkoDensity

/-!
# Optimal slope-two intercepts from independent zero-density estimates

The intercept is optimized for the numerical upper envelope, not for the zero
count itself. Guth–Maynard, Theorem 1.2 (doi:10.4007/annals.2026.203.2.6),
and Lewko (Palomar 2026-10-11-000010 v1) enter through the project's named
source hypotheses. The locally proved Ingham count supplies the left branch.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem ingham_left_intercept {σ a b : ℝ} (hs : σ ≤ a) (ha : a < 2)
    (hmon : 4 * a ≤ 3 + b)
    (hcontact : (2 * (1 - a) + b) * (2 - a) = 3 * (1 - a)) :
    3 * (1 - σ) / (2 - σ) ≤ 2 * (1 - σ) + b := by
  apply (div_le_iff₀ (by linarith only [hs, ha] : 0 < 2 - σ)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 3 + b - 2 * a - 2 * σ by linarith only [hs, hmon])
  nlinarith only [hcontact, h]

private theorem cap_right_intercept {σ a c b : ℝ} (hs : a ≤ σ) (hc : 2 ≤ c)
    (hcontact : (c - 2) * (1 - a) = b) :
    c * (1 - σ) ≤ 2 * (1 - σ) + b := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hs), hcontact]

private theorem guth_right_intercept {σ : ℝ} (hs : 7 / 10 ≤ σ) (h1 : σ ≤ 1) :
    guthMaynardExponent σ ≤ 2 * (1 - σ) + 6 / 65 := by
  have hcap : guthMaynardExponent σ ≤ (30 / 13) * (1 - σ) := by
    unfold guthMaynardExponent
    apply (div_le_iff₀ (by linarith only [hs] : 0 < 3 + 5 * σ)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hs)]
  exact hcap.trans (cap_right_intercept hs (by norm_num) (by norm_num))

/-- Six sixty-fifths is the exact minimum intercept for the pointwise
minimum of Ingham and Guth–Maynard before the positive power allowance. -/
theorem ingham_guth_slopeTwo_intercept_iff (b : ℝ) :
    (∀ σ ∈ Icc (1 / 2 : ℝ) 1, min (3 * (1 - σ) / (2 - σ)) (guthMaynardExponent σ)
      ≤ 2 * (1 - σ) + b) ↔ 6 / 65 ≤ b := by
  constructor
  · intro h
    have hp := h (7 / 10) (by constructor <;> norm_num)
    norm_num [guthMaynardExponent] at hp
    linarith only [hp]
  · intro hb σ hσ
    by_cases hs : σ ≤ 7 / 10
    · exact (min_le_left _ _).trans ((ingham_left_intercept (b := 6 / 65) hs
        (by norm_num) (by norm_num) (by norm_num)).trans (by linarith only [hb]))
    · exact (min_le_right _ _).trans ((guth_right_intercept (le_of_not_ge hs) hσ.2).trans
        (by linarith only [hb]))

/-- At nine thirteenths the Ingham branch meets Lewko's uniform cap. -/
theorem ingham_lewko_cap_slopeTwo_intercept_iff (b : ℝ) :
    (∀ σ ∈ Icc (1 / 2 : ℝ) 1, min (3 * (1 - σ) / (2 - σ)) ((39 / 17) * (1 - σ))
      ≤ 2 * (1 - σ) + b) ↔ 20 / 221 ≤ b := by
  constructor
  · intro h
    have hp := h (9 / 13) (by constructor <;> norm_num)
    norm_num at hp
    linarith only [hp]
  · intro hb σ hσ
    by_cases hs : σ ≤ 9 / 13
    · exact (min_le_left _ _).trans ((ingham_left_intercept (b := 20 / 221) hs
        (by norm_num) (by norm_num) (by norm_num)).trans (by linarith only [hb]))
    · exact (min_le_right _ _).trans ((cap_right_intercept (b := 20 / 221)
        (a := (9 / 13 : ℝ)) (c := (39 / 17 : ℝ)) (le_of_not_ge hs)
        (by norm_num) (by norm_num)).trans (by linarith only [hb]))

private theorem uniform_ingham_power_allowance {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
      rightInclusiveCount T σ ≤ C * T ^ (3 * (1 - σ) / (2 - σ) + ε) := by
  obtain ⟨C, hC, hc⟩ := exists_ingham_littlewood_density_all_heights
  refine ⟨C, hC, ?_⟩
  have hz := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  filter_upwards [hz.eventually (gt_mem_nhds (show 0 < ε / 3 by linarith)),
    eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hv hT hlog
  intro σ hσ
  let q : ℝ := 3 * (1 - σ) / (2 - σ)
  have hq : q ≤ 1 := (div_le_iff₀ (by linarith only [hσ.2] : 0 < 2 - σ)).mpr
    (by linarith only [hσ.1])
  have htpos : 0 < T := by linarith only [hT]
  have hlpos : 0 < Real.log T := by linarith only [hlog]
  have hloglog := (div_lt_iff₀ hlpos).mp
    (show Real.log (Real.log T) / Real.log T < ε / 3 from hv)
  have hlogpow : (Real.log T) ^ (2 + q) ≤ T ^ ε := by
    calc
      _ ≤ (Real.log T) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog (by linarith only [hq])
      _ ≤ _ := by
        rw [Real.rpow_def_of_pos hlpos, Real.rpow_def_of_pos htpos]
        apply Real.exp_le_exp.mpr
        linarith only [hloglog]
  calc
    _ ≤ C * (T ^ q * (Real.log T) ^ (2 + q)) :=
      (hc T hT σ hσ).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
    _ ≤ C * (T ^ q * T ^ ε) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg htpos.le _)) hC.le
    _ = _ := by rw [← Real.rpow_add htpos]

private theorem uniform_intercept_of_two_bounds {a b ε : ℝ} {E : ℝ → ℝ}
    (hε : 0 < ε) (left : ∀ σ ∈ Icc (1 / 2 : ℝ) 1, σ ≤ a →
      3 * (1 - σ) / (2 - σ) ≤ 2 * (1 - σ) + b)
    (right : ∀ σ ∈ Icc (1 / 2 : ℝ) 1, a ≤ σ → E σ ≤ 2 * (1 - σ) + b)
    (hs : ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
        rightInclusiveCount T σ ≤ D * T ^ (E σ + ε)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
      rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ) + b + ε) := by
  obtain ⟨B, hB, hi⟩ := uniform_ingham_power_allowance hε
  obtain ⟨D, hD, he⟩ := hs
  refine ⟨max B D, hB.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hi, he, eventually_ge_atTop (1 : ℝ)] with T hI hE hT
  intro σ hσ
  have ht : 0 ≤ T := zero_le_one.trans hT
  by_cases h : σ ≤ a
  · exact (hI σ hσ).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hT (by linarith only [left σ hσ h]))
      (Real.rpow_nonneg ht _) (hB.le.trans (le_max_left _ _)))
  · exact (hE σ hσ).trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hT (by linarith only [right σ hσ (le_of_not_ge h)]))
      (Real.rpow_nonneg ht _) (hD.le.trans (le_max_right _ _)))

/-- One constant and one height threshold cover the closed strip, for every
positive power allowance in the published Guth–Maynard estimate. -/
theorem uniform_slopeTwo_intercept_guth (hG : GuthMaynardDensityHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
      rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ) + 6 / 65 + ε) :=
  uniform_intercept_of_two_bounds (a := 7 / 10) hε
    (fun _ _ h => ingham_left_intercept h (by norm_num) (by norm_num) (by norm_num))
    (fun _ hσ h => guth_right_intercept h hσ.2) (uniform_guthMaynard_count hG hε)

/-- The registered uniform 39/17 cap suffices by itself on the right branch.
No uniformity loss at three quarters is required. -/
theorem uniform_slopeTwo_intercept_lewko (hL : LewkoDensityHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ ∈ Icc (1 / 2 : ℝ) 1,
      rightInclusiveCount T σ ≤ C * T ^ (2 * (1 - σ) + 20 / 221 + ε) := by
  obtain ⟨D, hD, hd⟩ := uniform_lewko_density_global hL hε
  apply uniform_intercept_of_two_bounds (a := 9 / 13)
    (E := fun σ => (39 / 17) * (1 - σ)) hε
  · intro σ _ h
    exact ingham_left_intercept h (by norm_num) (by norm_num) (by norm_num)
  · intro σ _ h
    exact cap_right_intercept h (by norm_num) (by norm_num)
  · exact ⟨D, hD, (eventually_ge_atTop (2 : ℝ)).mono fun T hT σ hσ => hd σ hσ T hT⟩

end RiemannResearch.Analysis.ActualZeroOrdinate
