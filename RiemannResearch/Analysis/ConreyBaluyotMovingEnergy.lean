/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotMovingFirstMoment
import RiemannResearch.Analysis.ConreyBaluyotMovingExcess

/-!
# Remove the linear term on every moving strip

The centered second moment differs from the squared approximation
error by an amount smaller than every prescribed inverse power of log
times T. The constants are uniform in the strike. Only the positive
mean square remains open in this sufficient route to slope two.

Source: the moving detector problem, at the adaptive scale T^(1-1 / k).
-/
noncomputable section
open Complex Set Filter MeasureTheory
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def movingLength (T : ℝ) (k : ℕ) : ℕ :=
  min ⌊movingScale T k ^ (1 + (1 : ℝ))⌋₊ (movingClip T k)

def gridProduct (T : ℝ) (k j : ℕ) (t : ℝ) : ℂ :=
  let σ := 1 / 2 + (k : ℝ) / Real.log T
  let z := (σ : ℂ) + (t : ℂ) * I
  riemannZeta z * integerMollifier σ (movingScale T j) (movingLength T j) z

def gridEnergy (T : ℝ) (k j : ℕ) : ℝ :=
  ∫ t in T / 2..T, ‖gridProduct T k j t - 1‖ ^ 2

theorem gridMoment_center {T : ℝ} (ht : 0 < T) (k j : ℕ) :
    gridMoment T k j - T / 2 - gridEnergy T k j =
      2 * (∫ t in T / 2..T, gridProduct T k j t - 1).re := by
  let σ := 1 / 2 + (k : ℝ) / Real.log T
  let f := gridProduct T k j
  let g := fun t => f t - 1
  have hst : T / 2 ≤ T := by linarith
  have hc : ContinuousOn f (uIcc (T / 2) T) := by
    let z := fun t : ℝ => (σ : ℂ) + (t : ℂ) * I
    have hz : Continuous z := by unfold z; fun_prop
    intro t h
    rw [uIcc_of_le hst] at h
    have hn : z t ≠ 1 := by
      intro he
      have hi := congrArg Complex.im he
      simp [z] at hi
      linarith only [ht,h.1,hi]
    exact (((analyticAt_riemannZeta hn).mul (analyticAt_integerMollifier σ (movingScale T j)
      (movingLength T j) (z t))).continuousAt.comp hz.continuousAt).continuousWithinAt
  have hg : ContinuousOn g (uIcc (T / 2) T) := hc.sub continuousOn_const
  have hi : IntervalIntegrable g volume (T / 2) T := hg.intervalIntegrable
  have hre : (∫ t in T / 2..T, (g t).re) = (∫ t in T / 2..T, g t).re :=
    Complex.reCLM.intervalIntegral_comp_comm hi
  have hr : IntervalIntegrable (fun t => 2 * (g t).re) volume (T / 2) T :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hg)).intervalIntegrable
  have hq : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume (T / 2) T :=
    (hg.norm.pow 2).intervalIntegrable
  have hM : gridMoment T k j = ∫ t in T / 2..T, ‖f t‖ ^ 2 := by
    unfold gridMoment effectiveCutoffMoment
    rw [show 2 * (T / 2) = T by ring]
    rfl
  have hid : (∫ t in T / 2..T, ‖f t‖ ^ 2) =
      ∫ t in T / 2..T, (‖g t‖ ^ 2 + 2 * (g t).re + 1) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.sub_im,Complex.one_im]
    ring
  rw [hM,hid,intervalIntegral.integral_add (hq.add hr) intervalIntegrable_const,
    intervalIntegral.integral_add hq hr, intervalIntegral.integral_const_mul,
    hre,intervalIntegral.integral_const, smul_eq_mul]
  change (∫ t in T / 2..T, ‖g t‖ ^ 2) + 2 * (∫ t in T / 2..T, g t).re +
    (T - T / 2) * 1 - T / 2 - (∫ t in T / 2..T, ‖g t‖ ^ 2) = 2 * (∫ t in T / 2..T, g t).re
  ring

/-- The actual complex linear integral saves every fixed log power,
including at the largest allowed strike. -/
theorem grid_linear_log_saving {B : ℝ} (hB : 0 < B) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k j : ℕ, 2 ≤ j → j ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ‖∫ t in T / 2..T, gridProduct T k j t - 1‖ * (Real.log T) ^ A ≤ C * T := by
  obtain ⟨C,hC,h⟩ := moving_firstMoment_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1),
    eventually_movingClip_short hB (A + A)] with T ht hl hc hshort
  intro k j hj hjk hb
  have hk := hj.trans hjk
  have hjb := ((Nat.cast_le (α := ℝ)).mpr hjk).trans hb
  let N := movingLength T j
  have ht1 : 1 < T := by linarith
  have ht0 := zero_lt_one.trans ht1
  have hl0 := Real.log_pos ht1
  have hy := (Real.one_lt_rpow ht1 (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
    (movingScale_calibration ht1 hj).1
  have hn : 1 ≤ N := by
    apply le_min
    · apply Nat.le_floor
      rw [Nat.cast_one]
      exact Real.one_le_rpow hy.le (by norm_num)
    · have hh := Nat.le_ceil (10 * movingScale T j * Real.log T)
      have h₁ : (1 : ℝ) ≤ (movingClip T j : ℝ) :=
        le_trans (one_le_mul_of_one_le_of_one_le (by linarith only [hy]) hl) hh
      exact_mod_cast h₁
  have hσ : 1 / 2 < 1 / 2 + (k : ℝ) / Real.log T := by
    have hk0 : 0 < k := by omega
    exact lt_add_of_pos_right _ (by positivity)
  rw [← mul_div_assoc] at hc
  have hσ' := (div_le_div_of_nonneg_right hb hl0.le).trans hc
  have hfirst := h T _ (movingScale T j) ht hσ (by linarith only [hσ']) hy N hn
  have hlen : (N : ℝ) ≤ (movingClip T j : ℝ) := by
    exact_mod_cast (show N ≤ movingClip T j from min_le_right _ _)
  have hq := (mul_le_mul_of_nonneg_right hlen (Real.rpow_nonneg hl0.le (A + A))).trans
    (hshort j hj hjb)
  rw [Real.rpow_add hl0] at hq
  have hs : Real.sqrt T * Real.sqrt N * (Real.log T) ^ A ≤ T := by
    apply le_of_sq_le_sq _ ht0.le
    rw [mul_pow, mul_pow, Real.sq_sqrt ht0.le, Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left hq ht0.le]
  apply (mul_le_mul_of_nonneg_right hfirst (Real.rpow_nonneg hl0.le A)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hC.le

theorem grid_energy_comparison {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k j : ℕ, 2 ≤ j → j ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |gridMoment T k j - T / 2 - gridEnergy T k j| ≤ C * T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨C,hC,h⟩ := grid_linear_log_saving hB (2 * B)
  refine ⟨2 * C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with T ht ht1
  intro k j hj hjk hb
  have ht0 := zero_lt_one.trans ht1
  have hl := Real.log_pos ht1
  have he := ht k j hj hjk hb
  rw [Real.rpow_def_of_pos hl] at he
  have hh := (le_div_iff₀ (Real.exp_pos _)).mpr he
  rw [div_eq_mul_inv (C * T),← Real.exp_neg] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -(Real.log (Real.log T) * (2 * B)) ≤ -2 * (k : ℝ)
      by linarith only [hb])) (by positivity))
  rw [gridMoment_center ht0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hh')
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  ring

def movingProduct (T : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  let σ := 1 / 2 + (k : ℝ) / Real.log T
  let z := (σ : ℂ) + (t : ℂ) * I
  riemannZeta z * integerMollifier σ (movingScale T k) (movingLength T k) z

def movingEnergy (T : ℝ) (k : ℕ) : ℝ :=
  ∫ t in T / 2..T, ‖movingProduct T k t - 1‖ ^ 2

theorem movingMoment_center {T : ℝ} (ht : 0 < T) (k : ℕ) :
    movingMoment T k - T / 2 - movingEnergy T k =
      2 * (∫ t in T / 2..T, movingProduct T k t - 1).re := by
  exact gridMoment_center ht k k

theorem moving_linear_log_saving {B : ℝ} (hB : 0 < B) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      ‖∫ t in T / 2..T, movingProduct T k t - 1‖ * (Real.log T) ^ A ≤ C * T := by
  obtain ⟨C,hC,h⟩ := grid_linear_log_saving hB A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  exact fun k hk hb => hT k k hk le_rfl hb

theorem moving_energy_comparison {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingMoment T k - T / 2 - movingEnergy T k| ≤ C * T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨C,hC,h⟩ := grid_energy_comparison hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  exact fun k hk hb => hT k k hk le_rfl hb

/-- Open approximation estimate for the actual clipped polynomial. -/
def MovingEnergyUpper (B : ℝ) : Prop :=
  ∃ K H : ℝ, 0 ≤ K ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingEnergy T k ≤ K * T * Real.exp (-2 * (k : ℝ))

theorem moving_moment_iff_energy {B : ℝ} (hB : 0 < B) :
    MovingMomentUpper B ↔ MovingEnergyUpper B := by
  obtain ⟨C,hC,h⟩ := moving_energy_comparison hB
  obtain ⟨U,hU⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (1 : ℝ)))
  constructor
  · rintro ⟨K,H,hK,hm⟩
    refine ⟨K * Real.exp 2 + C, max H U,by positivity,?_⟩
    intro T ht hd k hk hb
    obtain ⟨he,ht1⟩ := hU T ((le_max_right _ _).trans ht)
    have hm' := hm T ((le_max_left _ _).trans ht) hd k hk hb
    rw [(movingScale_calibration ht1 hk).2.2] at hm'
    linarith only [hm',(abs_le.mp (he k hk hb)).1]
  · rintro ⟨K,H,hK,he⟩
    refine ⟨(K + C) / Real.exp 2,max H U,by positivity,?_⟩
    intro T ht hd k hk hb
    obtain ⟨hm,ht1⟩ := hU T ((le_max_right _ _).trans ht)
    rw [(movingScale_calibration ht1 hk).2.2]
    have hh := he T ((le_max_left _ _).trans ht) hd k hk hb
    have heq : (K + C) / Real.exp 2 * T * (Real.exp 2 * Real.exp (-2 * (k : ℝ))) =
        (K + C) * T * Real.exp (-2 * (k : ℝ)) := by field_simp
    rw [heq]
    linarith only [hh,(abs_le.mp (hm k hk hb)).2]

theorem moving_75_14_of_energy (he : MovingEnergyUpper (75 / 14)) :
    MovingSlopeTwoExcess (75 / 14) :=
  moving_75_14_of_clipped_moment ((moving_moment_iff_energy (by norm_num)).mpr he)

#print axioms moving_linear_log_saving
#print axioms moving_moment_iff_energy
#print axioms moving_75_14_of_energy

end RiemannResearch.Analysis.ConreyBaluyot
