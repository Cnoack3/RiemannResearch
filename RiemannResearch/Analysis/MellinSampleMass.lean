import RiemannResearch.Analysis.MellinSamplePositive
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.MontgomeryMacroscopicGap
import RiemannResearch.Analysis.ActualZeroCountNormalization
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian mass on the positive zeta ordinates
Count labels with the same multiplicities as Ncount. Auxiliary estimates for
pages 5, 8 and 9 of *Mellin sampling at zeta ordinates*.
-/
noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MellinSamplePositive
open AriasRodgersHeight ActualZeroOrdinate ThreePrimeFirstGap
open MontgomeryPositiveGap MicroscopicRankCover

theorem label_atTop : Tendsto ordinate atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (Ncount 0 b)] with j hj
  exact (not_le.mp fun h => (Nat.not_lt_of_ge hj) ((ordinate_le_iff_count j b).mp h)).le

theorem label_positive (j : ℕ) : 0 < ordinate j := by
  obtain ⟨T, h, he⟩ := exists_cutoff_ordinate j
  rw [he]
  exact (cutoffOrdinate_bounds h).1

theorem count_atTop : Tendsto (fun R : ℝ => (Ncount 0 R : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun j => ?_)
  filter_upwards [eventually_ge_atTop (ordinate j)] with R hR
  exact ((ordinate_le_iff_count j R).mp hR).le

theorem count_ratio {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun R => (Ncount 0 (x * R) : ℝ) / Ncount 0 R) atTop (𝓝 x) := by
  have ht := (scaledHeightCount_tendsto hx).div (scaledHeightCount_tendsto zero_le_one) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
  have hu : 0 < unfoldedCutoff R :=
    div_pos (mul_pos (by linarith) (Real.log_pos hR)) (by positivity)
  simp only [Pi.div_apply, scaledHeightCount, one_mul, div_div_div_cancel_right₀ hu.ne']

theorem exp_label_sum : Summable (fun j => Real.exp (-(ordinate j) / 4)) := by
  have hsum := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left (65536 : ℝ)
  refine hsum.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  have hc := eventually_count_le_log_of_lt (c := 1)
    (by rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]; linarith [Real.pi_gt_d6])
  filter_upwards [label_atTop.eventually hc, eventually_gt_atTop (0 : ℕ)] with j hj hj0
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hp := label_positive j
  have hj' : (j : ℝ) < (Ncount 0 (ordinate j) : ℝ) := by
    exact_mod_cast (ordinate_le_iff_count j _).mp le_rfl
  have hs : (j : ℝ) ≤ (ordinate j)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le]
  have he : (ordinate j / 16)^4 ≤ Real.exp (ordinate j / 4) := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ ordinate j / 16)
      (show ordinate j / 16 ≤ Real.exp (ordinate j / 16) by
        linarith [Real.add_one_le_exp (ordinate j / 16)]) 4
    refine hh.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  change Real.exp (-(ordinate j) / 4) ≤ 65536 * (1 / (j : ℝ)^2)
  rw [neg_div, Real.exp_neg, inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀
    (Real.exp_pos _) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity) hs 2]

theorem weight_tail {R : ℝ} (hR : 0 < R) {j : ℕ} (h : 2 * R ≤ ordinate j) :
    weight ordinate R j ≤ Real.exp (-(ordinate j) / 4) := by
  rw [weight, Real.exp_le_exp]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * ordinate j - R by linarith)]

theorem weight_sum (R : ℝ) (hR : 0 < R) : Summable (weight ordinate R) :=
  exp_label_sum.of_norm_bounded_eventually <| by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [label_atTop.eventually (eventually_ge_atTop (2 * R))] with j hj
    rw [Real.norm_eq_abs, abs_of_pos (weight_pos _ _ _)]
    exact weight_tail hR hj

private def heightStep (U : ℝ) (j : ℕ) : ℝ := if j < Ncount 0 U then 1 else 0

private theorem heightStep_summable (U : ℝ) : Summable (heightStep U) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Ncount 0 U)) ?_
  intro j hj
  exact if_neg (mt Finset.mem_range.mpr hj)

private theorem heightStep_sum (U : ℝ) : ∑' j, heightStep U j = (Ncount 0 U : ℝ) := by
  have h : ∀ j ∉ Finset.range (Ncount 0 U), heightStep U j = 0 :=
    fun _ hj => if_neg (mt Finset.mem_range.mpr hj)
  rw [tsum_eq_sum h]
  calc
    _ = ∑ _j ∈ Finset.range (Ncount 0 U), (1 : ℝ) :=
      Finset.sum_congr rfl (fun _ hj => if_pos (Finset.mem_range.mp hj))
    _ = _ := by simp

private theorem weight_far {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) {j : ℕ}
    (h : ε * R ≤ |ordinate j - R|) :
    weight ordinate R j ≤ Real.exp (-(ε^2 / 2) * R) := by
  have hs := pow_le_pow_left₀ (mul_pos he hR).le h 2
  rw [sq_abs] at hs
  rw [weight, Real.exp_le_exp]
  field_simp
  nlinarith

/-- Split off a relative window and bound the far tail by a summable
majorant independent of the center. -/
private theorem weight_upper {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (he' : ε < 1)
    (j : ℕ) :
    weight ordinate R j ≤
      (heightStep ((1 + ε) * R) j - heightStep ((1 - ε) * R) j) +
        heightStep (2 * R) j * Real.exp (-(ε^2 / 2) * R) + Real.exp (-(ordinate j) / 4) := by
  have h₁ : (1 - ε) * R ≤ (1 + ε) * R := by nlinarith
  have h₂ : (1 + ε) * R ≤ 2 * R := by nlinarith
  have ha := Real.exp_pos (-(ordinate j) / 4)
  have hb := Real.exp_pos (-(ε^2 / 2) * R)
  simp only [heightStep, ← ordinate_le_iff_count]
  by_cases hlo : ordinate j ≤ (1 - ε) * R
  · rw [if_pos hlo, if_pos (hlo.trans h₁), if_pos (hlo.trans (h₁.trans h₂))]
    have hw := weight_far hR he (j := j) (by linarith [neg_le_abs (ordinate j - R)])
    linarith
  by_cases hhi : ordinate j ≤ (1 + ε) * R
  · rw [if_neg hlo, if_pos hhi, if_pos (hhi.trans h₂)]
    have hw : weight ordinate R j ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    linarith
  rw [if_neg hlo, if_neg hhi]
  by_cases ht : ordinate j ≤ 2 * R
  · rw [if_pos ht]
    have hw := weight_far hR he (j := j) (by linarith [le_abs_self (ordinate j - R)])
    linarith
  rw [if_neg ht]
  linarith [weight_tail hR (not_le.mp ht).le]

theorem mass_upper {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (he' : ε < 1) :
    mass ordinate R ≤
      ((Ncount 0 ((1 + ε) * R) : ℝ) - Ncount 0 ((1 - ε) * R)) +
        (Ncount 0 (2 * R) : ℝ) * Real.exp (-(ε^2 / 2) * R) +
        ∑' j, Real.exp (-(ordinate j) / 4) := by
  have hi := heightStep_summable ((1 + ε) * R)
  have hj := heightStep_summable ((1 - ε) * R)
  have hk := (heightStep_summable (2 * R)).mul_right (Real.exp (-(ε^2 / 2) * R))
  have h := (weight_sum R hR).tsum_le_tsum (weight_upper hR he he')
    (((hi.sub hj).add hk).add exp_label_sum)
  rw [((hi.sub hj).add hk).tsum_add exp_label_sum, (hi.sub hj).tsum_add hk,
    hi.tsum_sub hj, tsum_mul_right, heightStep_sum, heightStep_sum, heightStep_sum] at h
  exact h

private theorem mass_ratio_upper_limit {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    Tendsto (fun R =>
      (((Ncount 0 ((1 + ε) * R) : ℝ) - Ncount 0 ((1 - ε) * R)) +
        (Ncount 0 (2 * R) : ℝ) * Real.exp (-(ε^2 / 2) * R) +
        ∑' j, Real.exp (-(ordinate j) / 4)) /
        Ncount 0 R) atTop (𝓝 (2 * ε)) := by
  have hs := (count_ratio (x := 1 + ε) (by linarith)).sub (count_ratio (x := 1 - ε) (by linarith))
  have hexp : Tendsto (fun R => Real.exp (-(ε^2 / 2) * R)) atTop (𝓝 0) := by
    have ha : Tendsto (fun R : ℝ => (ε^2 / 2) * R) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ha
  have hm := (count_ratio (x := 2) (by norm_num)).mul hexp
  have ht := (tendsto_const_nhds (x := ∑' j, Real.exp (-(ordinate j) / 4))).div_atTop count_atTop
  have h := (hs.add hm).add ht
  rw [show (1 + ε) - (1 - ε) + 2 * 0 + 0 = 2 * ε by ring] at h
  refine h.congr fun R => ?_
  ring

/-- The Gaussian mass is negligible compared to the count up to its center. -/
theorem mass_ratio : Tendsto (fun R => mass ordinate R / (Ncount 0 R : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact ha.trans_le (div_nonneg (mass_pos (weight_sum R hR)).le (by positivity))
  · intro b hb
    let ε : ℝ := min (b / 4) (1 / 2)
    have he : 0 < ε := lt_min (by positivity) (by norm_num)
    have he' : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hb' : 2 * ε < b := by
      have : ε ≤ b / 4 := min_le_left _ _
      linarith
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (mass_ratio_upper_limit he he').eventually (gt_mem_nhds hb')] with R hR h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (mass_upper hR he he') (by positivity)) h

end RiemannResearch.Analysis.MellinSamplePositive
