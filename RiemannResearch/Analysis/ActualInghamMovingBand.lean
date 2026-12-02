/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergDensityInterpolation
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroCriticalLineTailFraction
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroTailReflection

/-!
# Ingham localization of the critical-line density-one question

The all-height tangent to the Gabriel–Littlewood estimate, as established in
`ActualSelbergDensityInterpolation`, prices the entire inclusive outer band.
For the published zero-density estimate see Chourasiya and Simonič,
*An explicit form of Ingham's zero density estimate*, Corollary 1,
<https://arxiv.org/abs/2507.15184>. The inner count below uses strict
inequalities at both ends and the same analytic multiplicities as the total.
-/

noncomputable section
open Filter Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- A single constant controls every real abscissa and every surplus at all
sufficiently large heights. Beyond the zero strip the count is zero. -/
theorem ingham_movingBand_count_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ σ g : ℝ, 1/2 ≤ σ →
      3 * Real.log (Real.log T) + g ≤ (4/3) * Real.log T * (σ-1/2) →
      rightInclusiveCount T σ ≤ C*T*Real.exp (-g) := by
  obtain ⟨C, H, hC, hH, hD⟩ := ingham_tangent_density_log_loss
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop H] with T hT σ g hσ hwidth
  have hTp : 0 < T := zero_lt_one.trans (hH.trans_le hT)
  by_cases hσ₁ : σ ≤ 1
  · apply (hD T hT σ ⟨hσ, hσ₁⟩).trans
    rw [Real.rpow_def_of_pos (Real.log_pos (hH.trans_le hT)), mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hwidth]))
      (mul_nonneg hC hTp.le)
  · have hz : rightInclusiveCount T σ = 0 := by
      unfold rightInclusiveCount realSum
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [not_le.mpr ((mem_cutoff.mp hρ).1.2.2.trans (lt_of_not_ge hσ₁))]
    rw [hz]
    positivity

/-- Abscissa for a far count of order at most T log T exp(-g). -/
def inghamDensityBandEdge (T g : ℝ) : ℝ :=
  1/2 + ((3/2) * Real.log (Real.log T) + (3/4) * g) / Real.log T

/-- The count in the open interval between the critical line and σ. -/
def rightOpenBandCount (T σ : ℝ) : ℝ :=
  realSum T (fun ρ => if 1/2 < ρ.re ∧ ρ.re < σ then 1 else 0)

/-- Equality at the outer edge is charged to the inclusive tail. -/
theorem rightOpenBandCount_add_inclusive {T σ : ℝ} (hσ : 1/2 < σ) :
    rightOpenBandCount T σ + rightInclusiveCount T σ = rightStrictTail T 0 := by
  rw [rightOpenBandCount, rightInclusiveCount, rightStrictTail, ← realSum_add]
  apply congrArg (realSum T)
  funext ρ
  simp only [add_zero]
  by_cases hf : σ ≤ ρ.re
  · simp [hf, not_lt.mpr hf]
    simpa only [one_div] using hσ.trans_le hf
  · simp [hf, lt_of_not_ge hf]

/-- All occurrences at and beyond the moving edge have vanishing proportion,
with no one-logarithm Selberg input. -/
theorem tendsto_inclusiveFraction_inghamDensityBandEdge (g : ℝ → ℝ)
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ =>
      rightInclusiveCount T (inghamDensityBandEdge T (g T)) / (Ncount 0 T : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := ingham_movingBand_count_bound
  have hupper : ∀ᶠ T : ℝ in atTop,
      rightInclusiveCount T (inghamDensityBandEdge T (g T)) / (Ncount 0 T : ℝ) ≤
        (16*Real.pi*C) * Real.exp (-(g T)) := by
    filter_upwards [hbound, eventually_count_ge_log, eventually_count_pos,
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hg.eventually_ge_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with T hb hn hN hL hgT hT
    have hLp : 0 < Real.log T := zero_lt_one.trans_le hL
    have he : 1/2 ≤ inghamDensityBandEdge T (g T) := by
      unfold inghamDensityBandEdge
      exact le_add_of_nonneg_right (div_nonneg (add_nonneg
        (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (mul_nonneg (by norm_num) hgT)) hLp.le)
    have hw : 3 * Real.log (Real.log T) + (g T - Real.log (Real.log T)) =
        (4/3) * Real.log T * (inghamDensityBandEdge T (g T) - 1/2) := by
      unfold inghamDensityBandEdge
      field_simp
      ring
    have hc := hb _ _ he hw.le
    have hexp : Real.exp (-(g T - Real.log (Real.log T))) =
        Real.log T * Real.exp (-(g T)) := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hLp]
    rw [hexp] at hc
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN : 0 < (Ncount 0 T : ℝ))).mpr
    apply hc.trans
    have hcoeff : 0 ≤ 16*Real.pi*C*Real.exp (-(g T)) := by positivity
    calc
      C*T*(Real.log T*Real.exp (-(g T))) =
          (16*Real.pi*C*Real.exp (-(g T))) * ((1/(16*Real.pi))*T*Real.log T) := by
            field_simp [Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hn hcoeff
  apply squeeze_zero' (Eventually.of_forall fun T =>
    div_nonneg (rightInclusiveCount_nonneg _ _) (Nat.cast_nonneg _)) hupper
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul (16*Real.pi*C)

/-- Critical-line density one is equivalent to a vanishing proportion in
the open right-hand band. The height function may grow arbitrarily slowly. -/
theorem criticalDensity_iff_rightOpenBand_ingham (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ =>
        rightOpenBandCount T (inghamDensityBandEdge T (g T)) / (Ncount 0 T : ℝ))
        atTop (𝓝 0) := by
  let n := fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)
  let b := fun T : ℝ => rightOpenBandCount T (inghamDensityBandEdge T (g T)) / (Ncount 0 T : ℝ)
  let f := fun T : ℝ => rightInclusiveCount T (inghamDensityBandEdge T (g T)) / (Ncount 0 T : ℝ)
  have hf : Tendsto f atTop (𝓝 0) := tendsto_inclusiveFraction_inghamDensityBandEdge g hg
  have hpart : ∀ᶠ T : ℝ in atTop, n T + 2 * (b T + f T) = 1 := by
    filter_upwards [eventually_count_pos, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      hg.eventually_gt_atTop 0] with T hN hL hgT
    have he : 1/2 < inghamDensityBandEdge T (g T) := by
      unfold inghamDensityBandEdge
      exact lt_add_of_pos_right _ (div_pos (add_pos_of_nonneg_of_pos
        (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (mul_pos (by norm_num) hgT))
        (zero_lt_one.trans_le hL))
    have hp := rightOpenBandCount_add_inclusive (T := T) he
    have hline := strictTail_zero_add_onLineCount T
    rw [strictTail_eq_twice_right T 0 le_rfl, ← hp] at hline
    dsimp only [n,b,f]
    rw [← add_div, ← mul_div_assoc, ← add_div, div_eq_iff (Nat.cast_pos.mpr hN).ne', one_mul]
    linarith only [hline]
  change Tendsto n atTop (𝓝 1) ↔ Tendsto b atTop (𝓝 0)
  constructor
  · intro hn
    have hb := (((tendsto_const_nhds (x := (1 : ℝ))).sub hn).const_mul (1/2 : ℝ)).sub hf
    simp only [sub_self, mul_zero] at hb
    apply hb.congr'
    filter_upwards [hpart] with T hT
    linarith only [hT]
  · intro hb
    have hn := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hb.add hf).const_mul (2 : ℝ))
    simp only [add_zero, mul_zero, sub_zero] at hn
    apply hn.congr'
    filter_upwards [hpart] with T hT
    linarith only [hT]

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.ingham_movingBand_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ingham_movingBand_count_bound
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.rightOpenBandCount_add_inclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rightOpenBandCount_add_inclusive
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.tendsto_inclusiveFraction_inghamDensityBandEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_inclusiveFraction_inghamDensityBandEdge
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.criticalDensity_iff_rightOpenBand_ingham' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms criticalDensity_iff_rightOpenBand_ingham

end RiemannResearch.Analysis.ActualZeroOrdinate
