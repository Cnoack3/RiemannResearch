/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualInghamMovingBand
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualSelbergDensityConventions

/-!
# Microscopic critical-line bands under a one-logarithm density estimate

A uniform inclusive Selberg bound at one fixed positive slope gives an
exponential tail in the variable `(β - 1 / 2) log T`. As a consequence,
critical-line density one is equivalent to decay in each fixed punctured
microscopic band. Only the height threshold used for the inner count may
depend on its width.

For the external analytic input see Baluyot, *On the Zeros of Riemann's
Zeta-function* (2017), Theorem 1.2.1. The repository's literature adapter
converts the strict source estimate to the inclusive count. Its slopes
satisfy `0 < a < 8/7`. The deductions below retain analytic multiplicities.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Normalize the inclusive right tail with a constant uniform in the scaled
width. This includes the outer-edge atoms, for every nonnegative real width. -/
theorem UniformSelbergDensity.inclusive_microscopic_tail {a : ℝ} (hs : UniformSelbergDensity a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ m : ℝ, 0 ≤ m →
      rightInclusiveCount T (1 / 2 + m / Real.log T) / (Ncount 0 T : ℝ) ≤
        K * Real.exp (-(a * m)) := by
  obtain ⟨C, H, hC, hH, hd⟩ := hs
  refine ⟨16 * Real.pi * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop H, eventually_count_ge_log, eventually_count_pos]
    with T hT hn hN m hm
  have hTp : 1 < T := hH.trans_le hT
  have hL : 0 < Real.log T := Real.log_pos hTp
  let σ : ℝ := 1 / 2 + m / Real.log T
  have hσ : 1 / 2 ≤ σ := le_add_of_nonneg_right (div_nonneg hm hL.le)
  by_cases hσ₁ : σ ≤ 1
  · have hc := (selbergDensityBound_iff_exp T C a (zero_lt_one.trans hTp)).mp (hd T hT) σ ⟨hσ, hσ₁⟩
    have he : -(a * Real.log T) * (σ - 1 / 2) = -(a * m) := by
      dsimp [σ]
      field_simp
      ring
    rw [he] at hc
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN : 0 < (Ncount 0 T : ℝ))).mpr
    apply hc.trans
    calc
      C * T * Real.log T * Real.exp (-(a * m)) =
          (16 * Real.pi * C * Real.exp (-(a * m))) * ((1 / (16 * Real.pi)) * T * Real.log T) := by
            field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)
  · have hz : rightInclusiveCount T σ = 0 := by
      unfold rightInclusiveCount realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [not_le.mpr ((mem_cutoff.mp hρ).1.2.2.trans (lt_of_not_ge hσ₁))]
    change rightInclusiveCount T σ / _ ≤ _
    rw [hz, zero_div]
    positivity

/-- Every sequence of widths diverging on the microscopic scale has
vanishing exterior fraction, with no restriction on its rate of divergence. -/
theorem tendsto_inclusiveFraction_selbergMovingBand {a : ℝ} (ha : 0 < a)
    (hs : UniformSelbergDensity a) (w : ℝ → ℝ) (hw : Tendsto w atTop atTop) :
    Tendsto (fun T : ℝ =>
      rightInclusiveCount T (1 / 2 + w T / Real.log T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨K, _, hk⟩ := hs.inclusive_microscopic_tail
  apply squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (rightInclusiveCount_nonneg _ _) (Nat.cast_nonneg _))
  · filter_upwards [hk, hw.eventually_ge_atTop 0] with T hb hT
    exact hb _ hT
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hw.const_mul_atTop ha)).const_mul K

private theorem rightOpenBand_nonneg (T σ : ℝ) : 0 ≤ rightOpenBandCount T σ := by
  apply realSum_nonneg
  intro ρ _
  split_ifs <;> norm_num

private theorem fraction_partition {T σ : ℝ} (hN : 0 < Ncount 0 T) (he : 1 / 2 < σ) :
    (N0 0 T : ℝ) / (Ncount 0 T : ℝ) +
      2 * (rightOpenBandCount T σ / (Ncount 0 T : ℝ) +
        rightInclusiveCount T σ / (Ncount 0 T : ℝ)) = 1 := by
  have hline := strictTail_zero_add_onLineCount T
  rw [strictTail_eq_twice_right T 0 le_rfl, ← rightOpenBandCount_add_inclusive he] at hline
  rw [← add_div, ← mul_div_assoc, ← add_div, div_eq_iff (Nat.cast_pos.mpr hN).ne', one_mul]
  linarith only [hline]

private theorem tendsto_openBand_of_criticalDensity {σ : ℝ → ℝ}
    (he : ∀ᶠ T in atTop, 1 / 2 < σ T)
    (h : Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun T : ℝ => rightOpenBandCount T (σ T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hu : ∀ᶠ T : ℝ in atTop, rightOpenBandCount T (σ T) / (Ncount 0 T : ℝ) ≤
      1 - (N0 0 T : ℝ) / (Ncount 0 T : ℝ) := by
    filter_upwards [he, eventually_count_pos] with T hσ hN
    have hpart := fraction_partition hN hσ
    have hN' : (0 : ℝ) ≤ (Ncount 0 T : ℝ) := Nat.cast_nonneg _
    have hb := div_nonneg (rightOpenBand_nonneg T (σ T)) hN'
    have hf := div_nonneg (rightInclusiveCount_nonneg T (σ T)) hN'
    linarith only [hpart, hb, hf]
  apply squeeze_zero' (Eventually.of_forall fun T =>
    div_nonneg (rightOpenBand_nonneg T _) (Nat.cast_nonneg _)) hu
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- Under a positive one-logarithm slope, any diverging width in units of
1/log T captures every obstruction to critical-line density one. -/
theorem criticalDensity_iff_selbergMovingBand {a : ℝ} (ha : 0 < a)
    (hs : UniformSelbergDensity a) (w : ℝ → ℝ) (hw : Tendsto w atTop atTop) :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ =>
        rightOpenBandCount T (1 / 2 + w T / Real.log T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have he : ∀ᶠ T : ℝ in atTop, 1 / 2 < 1 / 2 + w T / Real.log T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hw.eventually_gt_atTop 0] with T hT hwT
    exact lt_add_of_pos_right _ (div_pos hwT (Real.log_pos hT))
  refine ⟨tendsto_openBand_of_criticalDensity he, fun hb => ?_⟩
  have hf := tendsto_inclusiveFraction_selbergMovingBand ha hs w hw
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hb.add hf).const_mul (2 : ℝ))
  simp only [add_zero, mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [he, eventually_count_pos] with T hT hN
  have hpart := fraction_partition hN hT
  linarith only [hpart]

/-- First let T grow at each fixed positive integer width. A width can then
be chosen for the requested precision using one common exponential tail
constant. No rate uniform in the width is required for the inner counts. -/
theorem criticalDensity_iff_fixedSelbergBands {a : ℝ} (ha : 0 < a) (hs : UniformSelbergDensity a) :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      ∀ M : ℕ, 0 < M → Tendsto (fun T : ℝ =>
        rightOpenBandCount T (1 / 2 + (M : ℝ) / Real.log T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  have hedge (M : ℕ) (hM : 0 < M) :
      ∀ᶠ T : ℝ in atTop, 1 / 2 < 1 / 2 + (M : ℝ) / Real.log T := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact lt_add_of_pos_right _ (div_pos (Nat.cast_pos.mpr hM) (Real.log_pos hT))
  refine ⟨fun hd M hM => tendsto_openBand_of_criticalDensity (hedge M hM) hd, fun hinner => ?_⟩
  obtain ⟨K, _, hK⟩ := hs.inclusive_microscopic_tail
  have hc : Tendsto (fun M : ℕ => K * Real.exp (-(a * (M : ℝ)))) atTop (𝓝 0) := by
    have hn : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop ha)).const_mul K
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M, hM, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hc.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists
  filter_upwards [(hinner M hM).eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
      hK, hedge M hM, eventually_count_pos] with T hin hb hσ hN
  have hpart := fraction_partition hN hσ
  have hfar := (hb M (Nat.cast_nonneg M)).trans_lt hsmall
  have hnear0 := div_nonneg (rightOpenBand_nonneg T (1 / 2 + (M : ℝ) / Real.log T))
    (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))
  have hfar0 := div_nonneg (rightInclusiveCount_nonneg T (1 / 2 + (M : ℝ) / Real.log T))
    (Nat.cast_nonneg (Ncount 0 T) : 0 ≤ (Ncount 0 T : ℝ))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hpart, hin, hfar, hnear0, hfar0, hε]

/-- Baluyot's fixed slope one suffices to specialize the two-limit criterion. -/
theorem criticalDensity_iff_fixedBands_of_conreyBaluyot [ZeroDensityLiterature.ConreyBaluyot2017] :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      ∀ M : ℕ, 0 < M → Tendsto (fun T : ℝ =>
        rightOpenBandCount T (1 / 2 + (M : ℝ) / Real.log T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  criticalDensity_iff_fixedSelbergBands (a := 1) (by norm_num)
    (ZeroDensityLiterature.oneLogSlope (by norm_num) (by norm_num))

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.UniformSelbergDensity.inclusive_microscopic_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UniformSelbergDensity.inclusive_microscopic_tail

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_inclusiveFraction_selbergMovingBand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_inclusiveFraction_selbergMovingBand

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.criticalDensity_iff_selbergMovingBand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms criticalDensity_iff_selbergMovingBand

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.criticalDensity_iff_fixedSelbergBands' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms criticalDensity_iff_fixedSelbergBands

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.criticalDensity_iff_fixedBands_of_conreyBaluyot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms criticalDensity_iff_fixedBands_of_conreyBaluyot

end RiemannResearch.Analysis.ActualZeroOrdinate
