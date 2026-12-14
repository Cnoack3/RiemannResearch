/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFlexibleScale
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff
import RiemannResearch.Analysis.ConreyBaluyotBalancedScale
import RiemannResearch.Analysis.ConreyBaluyotLogLogRows
import RiemannResearch.Analysis.ConreyBaluyotMovingEulerTail
import RiemannResearch.Analysis.ActualMovingSlopeTwoDetector
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing the two Lambert masses on the moving grid

In the normalization of ConreyBaluyotBalancedScale the new absolute
row estimate replaces k/L by (k/L)² (1 + log L). Optimizing the scale
again gives a strictly larger variable exponent at every moving strike
for sufficiently large T. The extra exponent multiplied by k still
tends to zero uniformly on each fixed moving grid.

Source: the moving Selberg excess problem, the imported weighted CRT
estimates, and the variable-scale comparison of ConreyBaluyotFlexibleScale.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def logLogGain (T : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + Real.log ((Real.log T / k) ^ 2 / (1 + Real.log (Real.log T)))) /
    (Real.log T + k)

theorem logLog_balance_identity {T : ℝ} (ht : 1 < T) (hl : 1 ≤ Real.log T)
    {k : ℕ} (hk : 0 < k) :
    let a := 1 + logLogGain T k
    let y := powerScale T a
    y ^ (-2 * ((k : ℝ) / Real.log T)) = Real.exp (-a * (k : ℝ)) ∧
    T ^ (-(2 * movingSigma T k)) * y ^ 2 * (2 * movingSigma T k - 1) ^ 2 *
      (1 + Real.log (Real.log T)) = 4 * Real.exp (-a * (k : ℝ)) := by
  intro a y
  let R := (Real.log T / k) ^ 2 / (1 + Real.log (Real.log T))
  have ht0 := zero_lt_one.trans ht
  have hl0 := Real.log_pos ht
  have hs := Real.log_nonneg hl
  have hr : 0 < R := by unfold R; positivity
  have hk0 : 0 < (k : ℝ) := by positivity
  have hy : 0 < y := Real.exp_pos _
  have hf : logLogGain T k * (Real.log T + k) = k + Real.log R :=
    div_mul_cancel₀ _ (by positivity)
  have hg : Real.log T * (-(2 * movingSigma T k)) + (a / 2 * Real.log T + a / 2 * Real.log T) =
      -a * (k : ℝ) + Real.log R := by
    unfold a movingSigma
    have he : Real.log T * ((k : ℝ) / Real.log T) = k := by field_simp
    linarith only [hf, he]
  constructor
  · rw [Real.rpow_def_of_pos hy, show Real.log y = a / 2 * Real.log T by
      unfold y powerScale; rw [Real.log_exp]]
    congr 1
    field_simp
  · rw [Real.rpow_def_of_pos ht0, show y = Real.exp (a / 2 * Real.log T) by rfl,
      sq, ← Real.exp_add, ← Real.exp_add, hg, Real.exp_add, Real.exp_log hr]
    rw [show 2 * movingSigma T k - 1 = 2 * (k : ℝ) / Real.log T by unfold movingSigma; ring]
    unfold R
    field_simp <;> ring

/-- Strict comparison is made only where the second mass saves a factor. -/
theorem logLogGain_compare {T : ℝ} (hl : 16 ≤ Real.log T)
    (hl' : Real.log (Real.log T) ≤ Real.log T / 16) {k : ℕ} (hk : 2 ≤ k)
    (hc : (k : ℝ) ≤ Real.log T / 16) (hs : (k : ℝ) * (1 + Real.log (Real.log T)) < Real.log T) :
    balanceGain T k < logLogGain T k ∧ logLogGain T k ≤ 2 * balanceGain T k ∧
      1 + logLogGain T k ≤ 4 / 3 := by
  let r := Real.log T / k
  let s := 1 + Real.log (Real.log T)
  have hl0 : 0 < Real.log T := by linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hs1 : 1 ≤ s := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hs0 := zero_lt_one.trans_le hs1
  have hsr : s < r := (lt_div_iff₀ hk0).mpr (by unfold s; linarith only [hs])
  have hlow : Real.log r < Real.log (r ^ 2 / s) :=
    Real.log_lt_log hr ((lt_div_iff₀ hs0).mpr (by rw [sq]; exact mul_lt_mul_of_pos_left hsr hr))
  have hup := Real.log_le_log (by positivity) (div_le_self (sq_nonneg r) hs1)
  rw [Real.log_pow] at hup
  push_cast at hup
  have hlog : Real.log r ≤ Real.log (Real.log T) :=
    Real.log_le_log hr (div_le_self hl0.le (by linarith))
  have hd : 0 < Real.log T + k := by positivity
  change (k + Real.log r) / (Real.log T + k) < (k + Real.log (r ^ 2 / s)) / (Real.log T + k) ∧
    (k + Real.log (r ^ 2 / s)) / (Real.log T + k) ≤ 2 * ((k + Real.log r) / (Real.log T + k)) ∧
    1 + (k + Real.log (r ^ 2 / s)) / (Real.log T + k) ≤ 4 / 3
  refine ⟨(div_lt_div_iff_of_pos_right hd).mpr (by linarith only [hlow]), ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hd]
    linarith only [hup, hk0]
  · rw [← le_sub_iff_add_le', div_le_iff₀ hd]
    linarith only [hup, hlog, hl', hc, hl0]

private theorem logLogGain_range {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      (k : ℝ) ≤ Real.log T / 16 ∧ balanceGain T k < logLogGain T k ∧
      logLogGain T k ≤ 2 * balanceGain T k ∧ 1 + logLogGain T k ≤ 4 / 3 := by
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 16,
    (moving_ratio_tendsto_zero 1).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 16),
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 16),
    hlim.eventually_le_const (show 0 < 1 / (2 * B) by positivity)] with T hl hx hy h
  intro k hk hb
  have hl0 : 0 < Real.log T := by linarith
  have hj := Real.log_nonneg (show 1 ≤ Real.log T by linarith)
  rw [one_mul, div_le_iff₀ hl0] at hx
  rw [← mul_div_assoc, div_le_iff₀ hl0] at hy
  change (Real.log (Real.log T)) ^ 2 * Real.exp (-Real.log (Real.log T)) ≤
    1 / (2 * B) at h
  rw [Real.exp_neg, Real.exp_log hl0, ← div_eq_mul_inv,
    div_le_div_iff₀ hl0 (by positivity)] at h
  have hc : (k : ℝ) ≤ Real.log T / 16 := by linarith only [hb,hy]
  refine ⟨hc, logLogGain_compare hl (by linarith only [hx]) hk hc ?_⟩
  linarith only [hc, h, hl0, mul_le_mul_of_nonneg_right hb hj]

theorem logLogGain_moving_small {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      balanceGain T k < logLogGain T k ∧ logLogGain T k * k ≤ ε := by
  filter_upwards [logLogGain_range hB,
    balanceGain_moving_small hB (show 0 < ε / 2 by positivity)] with T hr he k hk hb
  obtain ⟨_,h1,h2,_⟩ := hr k hk hb
  refine ⟨h1, ?_⟩
  linarith only [he k hk hb, mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) k)]

theorem ScaleFits.logLog_rows {T y : ℝ} {k : ℕ} (hf : ScaleFits T k y) :
    |scaleRows T k y| ≤ 1418496 * T ^ (-(2 * movingSigma T k)) * y ^ 2 *
      (2 * movingSigma T k - 1) ^ 2 * (1 + Real.log (Real.log T)) := by
  obtain ⟨hy,_,hn,hnt,_,hs,hs1⟩ := hf.sizes
  have ht := hf.height
  have hl := hf.log_large
  have ht0 : 0 < T := by linarith
  have hl0 : 0 < Real.log T := by linarith
  have hy0 : 0 < y := by linarith
  have hd : 1 ≤ (2 * movingSigma T k - 1) * Real.log T := by
    rw [show (2 * movingSigma T k - 1) * Real.log T = 2 * (k : ℝ) by
      unfold movingSigma; field_simp; ring]
    linarith only [show (2 : ℝ) ≤ k by exact_mod_cast hf.depth]
  have hc : (scaleLength T y : ℝ) ≤ 11 * y * Real.log T := by
    have h1 := one_le_mul_of_one_le_of_one_le (show 1 ≤ y by linarith)
      (show 1 ≤ Real.log T by linarith)
    unfold scaleLength
    linarith only [h1, Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * y * Real.log T)]
  apply residueRows_loglog ht0 (by linarith) hs (by linarith) hd hy0 hf.weight_lower hn hnt hc
  have hu : (⌈8*T⌉₊ : ℝ) ≤ 9*T := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*T),ht]
  unfold eulerProductCut
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (scaleLength T y))]

/-- The new variable slope controls the actual centered energy, uniformly
through every fixed multiple of log log T. -/
theorem balanced_logLog_energy {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      let a := 1 + logLogGain T k
      scaleEnergy T k (powerScale T a) ≤ C * T * Real.exp (-a * (k : ℝ)) := by
  let D := 256 * Real.pi * 25600 + 2704
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2 * D + 512 * Real.pi * 5673984, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 16,
    eventually_powerScale_fits, logLogGain_range hB] with T ht hl hfit hrange k hk hb a
  have ht0 := zero_lt_one.trans ht
  obtain ⟨hc,hb',_,ha⟩ := hrange k hk hb
  have hg := (balanceGain_range hl hk hc).1.trans hb'
  have hf := hfit k hk hc a ⟨le_add_of_nonneg_right hg.le, ha⟩
  obtain ⟨hp,hr⟩ := logLog_balance_identity ht (by linarith) (show 0 < k by omega)
  have hu : scaleRows T k (powerScale T a) ≤ 5673984 * Real.exp (-a * (k : ℝ)) := by
    apply ((le_abs_self _).trans hf.logLog_rows).trans
    change T ^ (-(2 * movingSigma T k)) * powerScale T a ^ 2 * (2 * movingSigma T k - 1) ^ 2 *
      (1 + Real.log (Real.log T)) = 4 * Real.exp (-a * (k : ℝ)) at hr
    linarith only [hr]
  have he : Real.exp (-2 * (k : ℝ)) ≤ Real.exp (-a * (k : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold a; linarith only [ha])
      (Nat.cast_nonneg (α := ℝ) k))
  apply hf.energy.trans
  change powerScale T a ^ (-2 * ((k : ℝ) / Real.log T)) = Real.exp (-a * (k : ℝ)) at hp
  rw [hp]
  change D * T * _ + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hD ht0).le,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ Real.pi * T)]

/-- The proof uses the centered energy, the linear integral and Littlewood's
identity. No estimate for the zero count is required as a premise. -/
theorem balanced_logLog_excess {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      rightLogExcessWindow (T / 2) T (movingSigma T k) ≤
        C * T * Real.exp (-(1 + logLogGain T k) * (k : ℝ)) := by
  obtain ⟨η,Y,U,A,hη,hA,h⟩ := excess_le_scaleEnergy
  obtain ⟨D,hD,hd⟩ := balanced_logLog_energy hB
  refine ⟨(A+D)/(4 * Real.pi), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 16 Y), eventually_powerScale_fits, hd,
    logLogGain_range hB, (moving_ratio_tendsto_zero B).eventually_le_const hη]
    with T hu ht hL hfit he hrange hcap k hk hb
  have hl := (le_max_left _ _).trans hL
  have hl0 := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  rw [← mul_div_assoc] at hcap
  have hq := (div_le_div_of_nonneg_right hb hl0.le).trans hcap
  obtain ⟨h16,hb',_,ha⟩ := hrange k hk hb
  have hg := (balanceGain_range hl hk h16).1.trans hb'
  let a := 1 + logLogGain T k
  have hf := hfit k hk h16 a ⟨le_add_of_nonneg_right hg.le,ha⟩
  have hy : Y ≤ powerScale T a := by linarith only [hf.large, (le_max_right _ _).trans hL, hl0]
  have hw := h T hu k hq _ hy hf
  have hex : Real.exp (-2 * (k : ℝ)) ≤ Real.exp (-(1 + logLogGain T k) * (k : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ha])
      (Nat.cast_nonneg (α := ℝ) k))
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * Real.pi)).mp
  rw [show 4 * Real.pi * ((A+D)/(4 * Real.pi) * T *
      Real.exp (-(1 + logLogGain T k) * (k : ℝ))) =
      (A+D) * T * Real.exp (-(1 + logLogGain T k) * (k : ℝ)) by field_simp [Real.pi_ne_zero]]
  unfold a at hw
  linarith only [hw, he k hk hb, mul_le_mul_of_nonneg_left hex (mul_pos hA ht0).le]

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.balanced_logLog_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms balanced_logLog_energy

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.balanced_logLog_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms balanced_logLog_excess

/--
info: 'RiemannResearch.Analysis.ConreyBaluyot.logLogGain_moving_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logLogGain_moving_small

end RiemannResearch.Analysis.ConreyBaluyot
