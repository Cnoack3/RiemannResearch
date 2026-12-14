/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualSelbergExcessProfiles
import RiemannResearch.Analysis.ActualSelbergNearExcessCriterion
import RiemannResearch.Analysis.ActualSelbergTransitionWindow
import RiemannResearch.Analysis.ActualZeroDensityWindow
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualMovingExcessGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform moving excess with the upper endpoint retained

Write L = log T and k = (v - 1/2)L. One constant works for all admissible
slopes and all lower heights. The first region spends a fixed multiplicative
constant on the square root estimate. In the second region the curved
Ingham estimate pays all of its logarithms at the strike. The same comparison
then holds throughout the whole interval of integration.

Source: the moving-excess question and the two proved estimates in
ActualSelbergOne. The Ingham profile is the one in Chourasiya and Simonič,
Theorem 1, https://arxiv.org/abs/2507.15184.
-/
noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The denominator-cleared comparison retains the curvature term. -/
theorem moving_rate_identity {v a : ℝ} (hv : v ≤ 1) (T : ℝ) :
    let q := 3 * (1 - v) / (2 - v)
    (2 - v) * ((1 - q - a * (v - 1 / 2)) * Real.log T -
      (1 + q) * Real.log (Real.log T)) =
      (2 - a * (2 - v)) * ((v - 1 / 2) * Real.log T) -
        (5 - 4 * v) * Real.log (Real.log T) := by
  dsimp only
  have hd : 0 < 2 - v := by linarith only [hv]
  field_simp
  ring

private theorem rate_comparison_above {T a v σ : ℝ} (ht : 1 < Real.log T) (ha : 0 ≤ a)
    (hv : 1 / 2 ≤ v) (hs : σ ∈ Icc v 1)
    (hb : (5 - 4 * v) * Real.log (Real.log T) ≤
      (2 - a * (2 - v)) * ((v - 1 / 2) * Real.log T)) :
    let q := 3 * (1 - σ) / (2 - σ)
    (1 + q) * Real.log (Real.log T) ≤ (1 - q - a * (σ - 1 / 2)) * Real.log T := by
  have hl := zero_lt_one.trans ht
  have hj := Real.log_pos ht
  have hv1 := hs.1.trans hs.2
  have h0 := mul_pos (show 0 < 5 - 4 * v by linarith) hj
  have hp : 0 ≤ 2 - a * (2 - v) := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn.le (mul_nonneg (sub_nonneg.mpr hv) hl.le)
    exact (not_lt.mpr h) (h0.trans_le hb)
  have hd : 0 < 2 - σ := by linarith only [hs.2]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hd
  rw [moving_rate_identity hs.2]
  apply sub_nonneg.mpr
  calc
    _ ≤ (5 - 4 * v) * Real.log (Real.log T) :=
      mul_le_mul_of_nonneg_right (by linarith only [hs.1]) hj.le
    _ ≤ _ := hb
    _ ≤ _ := mul_le_mul
      (by linarith only [mul_le_mul_of_nonneg_left hs.1 ha])
      (mul_le_mul_of_nonneg_right (by linarith only [hs.1]) hl.le)
      (mul_nonneg (sub_nonneg.mpr hv) hl.le)
      (by linarith only [hp,mul_le_mul_of_nonneg_left hs.1 ha])

/-- This is a local count estimate on [v,1]. All of that interval is needed
when integrating the excess, even at a single strike v. -/
private theorem excess_of_right_profile {T H v a C : ℝ} (ht : 1 < T) (hh : H ≤ T)
    (hv : v ≤ 1) (ha : 1 ≤ a) (hc : 0 ≤ C)
    (h : ∀ σ ∈ Icc v 1, rightInclusiveCount T σ ≤ C * T * Real.log T *
      Real.exp (-(a * Real.log T) * (σ - 1 / 2))) :
    rightLogExcessWindow H T v ≤ C * T * (Real.exp (-a * ((v - 1 / 2) * Real.log T)) -
      Real.exp (-a * (Real.log T / 2))) := by
  have hl := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have ha0 := zero_lt_one.trans_le ha
  let x := -a * ((v - 1 / 2) * Real.log T)
  let s := a * Real.log T
  have hs : 0 < s := mul_pos ha0 hl
  have he : 0 ≤ 1 - Real.exp (-s * (1 - v)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sub_nonneg.mpr hv)))
  have hw (σ : ℝ) (hσ : σ ∈ Icc v 1) : rightInclusiveWindow H T σ ≤
      C * T * Real.log T * Real.exp x * Real.exp (-s * (σ - v)) := by
    rw [rightInclusiveWindow_eq_sub hh, mul_assoc _ (Real.exp x), ← Real.exp_add,
      show x + -s * (σ - v) = -(a * Real.log T) * (σ - 1 / 2) by unfold x s; ring]
    exact (sub_le_self _ (rightInclusiveCount_nonneg _ _)).trans (h σ hσ)
  apply (excess_le_of_anchored_count hv hs hw).trans
  have hp : C * T * Real.log T * Real.exp x / s ≤ C * T * Real.exp x := by
    rw [div_le_iff₀ hs]
    unfold s
    linarith only [mul_le_mul_of_nonneg_right ha
      (show 0 ≤ C * T * Real.log T * Real.exp x by positivity)]
  apply (mul_le_mul_of_nonneg_right hp he).trans_eq
  rw [mul_assoc, mul_sub (Real.exp x), mul_one, ← Real.exp_add,
    show x + -s * (1 - v) = -a * (Real.log T / 2) by unfold x s; ring]

/-- One constant works for all slopes, all strikes, and all lower heights
in the two indicated regions. The first region includes every bounded k. -/
theorem moving_excess_rates (J : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ H : ℝ, H ≤ T →
      ∀ v ∈ Icc (1 / 2 : ℝ) 1, ∀ a : ℝ, 1 ≤ a →
      let k := (v - 1 / 2) * Real.log T
      (a - 1) * k ≤ J ∨
        (5 - 4 * v) * Real.log (Real.log T) ≤ (2 - a * (2 - v)) * k →
      rightInclusiveCount T v ≤ C * T * Real.log T * Real.exp (-a * k) ∧
      rightLogExcessWindow H T v ≤ C * T *
        (Real.exp (-a * k) - Real.exp (-a * (Real.log T / 2))) := by
  obtain ⟨A,S,hA,_,hs⟩ := uniformSelbergDensity_one
  obtain ⟨D,hD,hi⟩ := exists_selberg_count_of_ingham_profile_comparison
  let C := max (A * Real.exp J) D
  have hc : 0 < C := hD.trans_le (le_max_right _ _)
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop S, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with T hS ht hl H hh v hv a ha k h
  have ht1 : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht1
  have hl0 := Real.log_pos ht1
  have ha0 := zero_lt_one.trans_le ha
  have hperiod : 0 ≤ Real.log T / 2 - k := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_right hv.2 hl0.le]
  rcases h with h|h
  · have hp : A * Real.exp (-k) ≤ C * Real.exp (-a * k) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) hA
    constructor
    · have hd := (selbergDensityBound_iff_exp T A 1 ht0).mp (hs T hS) v hv
      rw [show -(1 * Real.log T) * (v - 1 / 2) = -k by unfold k; ring] at hd
      linarith only [hd,mul_le_mul_of_nonneg_right hp (mul_pos ht0 hl0).le]
    · have hd := rightLogExcessWindow_le_of_selbergDensity hh ht1 zero_lt_one hv (hs T hS)
      rw [div_one,show -(1 * Real.log T) * (v - 1 / 2) = -k by unfold k; ring,
        show -(1 * Real.log T) * (1 - 1 / 2) = -k + -(Real.log T / 2 - k) by ring,
        Real.exp_add] at hd
      have hmono := Real.exp_le_exp.mpr (show -a * (Real.log T / 2 - k) ≤
          -(Real.log T / 2 - k) by linarith only [mul_le_mul_of_nonneg_right ha hperiod])
      have hpos := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hperiod))
      have hmul := mul_le_mul hp (sub_le_sub_left hmono 1) hpos (by positivity)
      rw [show -a * (Real.log T / 2) = -a * k + -a * (Real.log T / 2 - k) by ring,
        Real.exp_add]
      linarith only [hd,mul_le_mul_of_nonneg_right hmul ht0.le]
  · have hb (σ : ℝ) (hσ : σ ∈ Icc v 1) : rightInclusiveCount T σ ≤
        C * T * Real.log T * Real.exp (-(a * Real.log T) * (σ - 1 / 2)) := by
      have he := hi T ht σ ⟨hv.1.trans hσ.1,hσ.2⟩ a
        (rate_comparison_above hl ha0.le hv.1 hσ h)
      rw [mul_assoc,selberg_power_kernel_eq_exp T a σ ht0] at he
      rw [mul_assoc C T, mul_assoc C]
      exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    refine ⟨?_,excess_of_right_profile ht1 hh hv.2 ha hc.le hb⟩
    rw [show -a * k = -(a * Real.log T) * (v - 1 / 2) by unfold k; ring]
    exact hb v ⟨le_rfl,hv.2⟩

/-- Uniform on the full strip with a height-dependent slope. For any fixed
c the constant does not depend on T, v, or the start of the height window. -/
theorem moving_excess_full_strip {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      let a := 1 + c / Real.log (Real.log T)
      SelbergDensityBound T C a ∧
      ∀ H : ℝ, H ≤ T → ∀ v ∈ Icc (1 / 2 : ℝ) 1,
        rightLogExcessWindow H T v ≤ C * T *
          (Real.exp (-a * ((v - 1 / 2) * Real.log T)) - Real.exp (-a * (Real.log T / 2))) := by
  obtain ⟨D,hD,hd⟩ := selberg_ingham_uniform_slopes
  let C := D * Real.exp (6 * c) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hd,eventually_gt_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (3*c)]
    with T ht ht1 hL a
  change 3 * c ≤ Real.log (Real.log T) at hL
  have hL0 : 0 < Real.log (Real.log T) := by linarith
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hb : a ≤ 4 / 3 := by
    unfold a
    rw [← le_sub_iff_add_le',div_le_iff₀ hL0]
    linarith
  have he := ht a ⟨ha,hb⟩
  rw [show 6 * (a - 1) * Real.log (Real.log T) = 6 * c by
    unfold a; rw [add_sub_cancel_left,mul_assoc,div_mul_cancel₀ _ hL0.ne']] at he
  have hT := zero_lt_one.trans ht1
  have hlog := Real.log_pos ht1
  have hh : SelbergDensityBound T C a := by
    intro σ hv
    apply (he σ hv).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      zero_le_one) (by positivity)) hlog.le
  refine ⟨hh,?_⟩
  intro H hH v hv
  apply excess_of_right_profile ht1 hH hv.2 ha hC.le
  intro σ hs
  exact (selbergDensityBound_iff_exp T C a hT).mp hh σ ⟨hv.1.trans hs.1,hs.2⟩

/-- At 9/8 the outer portion of the moving range starts no later than
(48/5) log log T. No log factor multiplies this excess bound. -/
theorem moving_excess_nine_eighths :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ H : ℝ, H ≤ T →
      ∀ v ∈ Icc (1 / 2 : ℝ) 1,
      let k := (v - 1 / 2) * Real.log T
      k ≤ 2 ∨ (48 / 5) * Real.log (Real.log T) ≤ k →
      rightLogExcessWindow H T v ≤ C * T *
        (Real.exp (-(9 / 8) * k) - Real.exp (-(9 / 8) * (Real.log T / 2))) := by
  obtain ⟨C,hC,hr⟩ := moving_excess_rates (1 / 4)
  refine ⟨C,hC,?_⟩
  filter_upwards [hr, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hl H hh v hv k hk
  apply (h H hh v hv (9 / 8) (by norm_num) ?_).2
  change (9 / 8 - 1) * k ≤ 1 / 4 ∨
    (5 - 4 * v) * Real.log (Real.log T) ≤ (2 - 9 / 8 * (2 - v)) * k
  rcases hk with hk|hk
  · left; linarith
  right
  have hj := Real.log_nonneg hl
  have hk0 : 0 ≤ k := (by positivity : 0 ≤ 48 / 5 * Real.log (Real.log T)).trans hk
  linarith only [hk,mul_le_mul_of_nonneg_right hv.1 hk0,mul_le_mul_of_nonneg_right hv.1 hj]

/-- Every fixed b > 6 gives a fixed slope 4/3 - 2/b strictly above one,
uniform from b log log T to the right edge. -/
theorem moving_excess_outer {b : ℝ} (hb : 6 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ H : ℝ, H ≤ T →
      ∀ v ∈ Icc (1 / 2 : ℝ) 1,
      let k := (v - 1 / 2) * Real.log T
      let a := 4 / 3 - 2 / b
      b * Real.log (Real.log T) ≤ k →
      rightLogExcessWindow H T v ≤ C * T *
        (Real.exp (-a * k) - Real.exp (-a * (Real.log T / 2))) := by
  obtain ⟨C,hC,hr⟩ := moving_excess_rates 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hr, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hl H hh v hv k a hk
  have hb0 : 0 < b := by linarith
  have ha : 1 ≤ a := by unfold a; field_simp; linarith
  apply (h H hh v hv a ha ?_).2
  right
  have hj := Real.log_nonneg hl
  have hk0 : 0 ≤ k := (by positivity : 0 ≤ b * Real.log (Real.log T)).trans hk
  have he : (2 - a * (2 - 1 / 2)) * b = 3 := by unfold a; field_simp; ring
  have hp : 0 ≤ 2 - a * (2 - 1 / 2) :=
    nonneg_of_mul_nonneg_left (by rw [he]; norm_num) hb0
  change (5 - 4 * v) * Real.log (Real.log T) ≤ (2 - a * (2 - v)) * k
  linarith only [mul_le_mul_of_nonneg_left hk hp, congrArg (fun z => z * Real.log (Real.log T)) he,
    mul_le_mul_of_nonneg_right hv.1 hj,
    mul_le_mul_of_nonneg_right hv.1 (mul_nonneg (zero_le_one.trans ha) hk0)]

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.moving_excess_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_excess_rates

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.moving_excess_nine_eighths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_excess_nine_eighths

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.moving_excess_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_excess_outer

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.moving_excess_full_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_excess_full_strip

end RiemannResearch.Analysis.ActualZeroOrdinate
