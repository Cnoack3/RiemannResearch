/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff
import RiemannResearch.Analysis.ConreyBaluyotVariableMoment

/-!
# A one-sided finite mollified moment for the shrinking strip

The inequality taking the actual clipped polynomial to the zero sum
and the lower bound for its second moment are unconditional. The upper
bound on the centered moment is a sufficient analytic hypothesis.

Source: the requested discharge of MovingSlopeTwoExcess (75 / 14).
The underlying variable-length Littlewood inequality and truncation
estimate are proved in the imported Conrey–Baluyot modules.
-/

noncomputable section
open Set Filter
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

/-- The strike is indexed by k and the Mellin scale by j. On the
diagonal one recovers the moving detector. The row j = 2 keeps the
square root scale at every strike. -/
def gridMoment (T : ℝ) (k j : ℕ) : ℝ :=
  let σ := 1 / 2 + (k : ℝ) / Real.log T
  effectiveCutoffMoment σ (movingScale T j) 1 σ (T / 2) (movingClip T j)

/-- With no upper moment input, the centered finite integral controls
the true excess from above up to the cap error. -/
theorem eventually_gridMoment_detector {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k j : ℕ, 2 ≤ j → j ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      4 * Real.pi * rightLogExcessWindow (T / 2) T (1 / 2 + (k : ℝ) / Real.log T) ≤
        gridMoment T k j - T / 2 + C * Real.log T := by
  obtain ⟨η,Y,D,H,hη,_,hY,hD,hH,hw⟩ :=
    exists_uniform_dyadic_logExcess_le_actual_variable_moment (ε := 1) zero_le_one
  refine ⟨1458 + 4 * Real.pi * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * H), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (Y ^ ((1 / 2 : ℝ)⁻¹)),
    (moving_ratio_tendsto_zero B).eventually_le_const hη,
    eventually_movingClip_short hB 0] with T ht hl hpow hηT hclip
  intro k j hj hjk hkb
  have hjb := ((Nat.cast_le (α := ℝ)).mpr hjk).trans hkb
  let y := movingScale T j
  let S := T / 2
  let σ := 1 / 2 + (k : ℝ) / Real.log T
  have hs : H ≤ S := by unfold S; linarith only [ht]
  have hs1 : 1 ≤ S := by linarith only [hs,hH]
  have hs0 := zero_lt_one.trans_le hs1
  have ht1 : 1 < T := by linarith only [ht,hH]
  have hst : S ≤ T := by unfold S; linarith only [ht1]
  have h2s : 2 * S = T := by unfold S; ring
  have hl0 := Real.log_pos ht1
  obtain ⟨hscale,hjstrike,_⟩ := movingScale_calibration ht1 hj
  have hstrike := hjstrike.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hl0.le)
  have hy : Y ≤ y := by
    have hy0 := zero_lt_one.trans hY
    calc
      Y = (Y ^ ((1 / 2 : ℝ)⁻¹)) ^ (1 / 2 : ℝ) :=
        (Real.rpow_inv_rpow hy0.le (by norm_num : (1 / 2 : ℝ) ≠ 0)).symm
      _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      _ ≤ y := hscale
  have hy1 := hY.trans_le hy
  have hy0 := zero_lt_one.trans hy1
  have hn : 10 * y * Real.log T ≤ (movingClip T j : ℝ) := Nat.le_ceil _
  have hN := hclip j hj hjb
  rw [Real.rpow_zero, mul_one] at hN
  have hys : y ≤ S := by
    unfold S
    linarith only [hn,hN,le_mul_of_one_le_right hy0.le hl,hy0]
  have hlst := Real.log_le_log hs0 hst
  have hσ : 1 / 2 < σ := lt_add_of_pos_right _ ((one_div_pos.mpr
    (Real.log_pos hy1)).trans_le hstrike)
  have hση : σ ≤ 1 / 2 + η := by
    rw [← mul_div_assoc] at hηT
    exact add_le_add le_rfl ((div_le_div_of_nonneg_right hkb hl0.le).trans hηT)
  have he := hw S y σ hs hy (add_le_add le_rfl hstrike) hση
  rw [max_eq_left hys] at he
  have htr := mollifiedSecondMoment_effectiveCutoff_error_le_const hσ hy1.le hys hσ.le 1
    (movingClip T j) ((mul_le_mul_of_nonneg_left hlst (by positivity : 0 ≤ 10*y)).trans hn)
  have hj := dyadicJensenExcess_le (E := mollifiedSecondMoment σ y 1 σ S (2 * S) - S) hs0
  have he' := (le_div_iff₀ (by positivity : 0 < 4 * Real.pi)).mp (sub_le_iff_le_add.mpr he)
  rw [h2s] at he' hj htr
  change 4 * Real.pi * rightLogExcessWindow S T σ ≤
    effectiveCutoffMoment σ y 1 σ S (movingClip T j) - S + _ * Real.log T
  linarith only [he',hj,(le_abs_self _).trans htr,hl,
    mul_le_mul_of_nonneg_left hlst (by positivity : 0 ≤ 4 * Real.pi * D)]

/-- The Mellin-weighted polynomial has support at most min(⌊y²⌋,⌈10 y log T⌉).
Here T denotes the *upper* height of the block. -/
def movingMoment (T : ℝ) (k : ℕ) : ℝ :=
  let σ := 1 / 2 + (k : ℝ) / Real.log T
  effectiveCutoffMoment σ (movingScale T k) 1 σ (T / 2) (movingClip T k)

/-- With no upper moment input, the centered finite integral controls
the true excess from above up to the cap error. -/
theorem eventually_movingMoment_detector {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      4 * Real.pi * rightLogExcessWindow (T / 2) T (1 / 2 + (k : ℝ) / Real.log T) ≤
        movingMoment T k - T / 2 + C * Real.log T := by
  obtain ⟨C,hC,h⟩ := eventually_gridMoment_detector hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  exact fun k hk hb => hT k k hk le_rfl hb

theorem eventually_movingMoment_lower {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
        T / 2 - C * Real.log T ≤ movingMoment T k := by
  obtain ⟨C,hC,h⟩ := eventually_movingMoment_detector hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T ht
  intro k hk hb
  have hl := (mul_nonneg (by positivity : 0 ≤ 4 * Real.pi)
    (rightLogExcessWindow_nonneg _ _ _)).trans (ht k hk hb)
  linarith only [hl]

/-- Open signed estimate. There is one uniform constant across the grid.
No absolute values of individual twists are needed. -/
def MovingMomentUpper (B : ℝ) : Prop :=
  ∃ K H : ℝ, 0 ≤ K ∧ ∀ T : ℝ, H ≤ T →
    T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
    ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingMoment T k - T / 2 ≤ K * T *
        movingScale T k ^ (-2 * ((k : ℝ) / Real.log T))

theorem MovingMomentUpper.excess {B : ℝ} (hB : 0 < B) (hm : MovingMomentUpper B) :
    MovingSlopeTwoExcess B := by
  obtain ⟨K,H,hK,hm⟩ := hm
  obtain ⟨C,hC,h⟩ := eventually_movingMoment_detector hB
  obtain ⟨U,hU⟩ := eventually_atTop.1 (h.and ((eventually_gt_atTop (1 : ℝ)).and
    ((moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1/4))))
  apply (moving_excess_iff_block_grid hB).mpr
  refine ⟨(K * Real.exp 2 + 2*C) / (4 * Real.pi),max H U, by positivity,?_⟩
  intro T ht hd k hk hb
  obtain ⟨hw,ht1,hcap⟩ := hU T ((le_max_right _ _).trans ht)
  have hm' := hm T ((le_max_left _ _).trans ht) hd k hk hb
  rw [(movingScale_calibration ht1 hk).2.2] at hm'
  have hl := Real.log_pos ht1
  rw [← mul_div_assoc] at hcap
  have hh := (div_le_div_of_nonneg_right hb hl.le).trans hcap
  have hlog := moving_log_cost ht1
    (show 1 / 2 + (k : ℝ) / Real.log T ≤ 3 / 4 by linarith only [hh])
  rw [moving_power_eq (zero_lt_one.trans ht1), add_sub_cancel_left,
    div_mul_cancel₀ _ hl.ne'] at hlog
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * Real.pi)).mp
  rw [show 4 * Real.pi * ((K * Real.exp 2 + 2 * C) / (4 * Real.pi) * T *
      Real.exp (-2 * (k : ℝ))) = (K * Real.exp 2 + 2 * C) * T * Real.exp (-2 * (k : ℝ))
      by field_simp [Real.pi_ne_zero]]
  linarith only [hw k hk hb, hm', mul_le_mul_of_nonneg_left hlog hC]

theorem moving_75_14_of_clipped_moment (hm : MovingMomentUpper (75 / 14)) :
    MovingSlopeTwoExcess (75 / 14) :=
  hm.excess (by norm_num)

#print axioms eventually_movingMoment_lower
#print axioms moving_75_14_of_clipped_moment

end RiemannResearch.Analysis.ConreyBaluyot
