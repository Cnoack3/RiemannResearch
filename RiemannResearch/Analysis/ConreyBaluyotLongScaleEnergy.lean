/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotFullProductGram
import RiemannResearch.Analysis.ConreyBaluyotFirstDepth
import RiemannResearch.Analysis.ConreyBaluyotCRTDiscrepancy
import RiemannResearch.Analysis.ConreyBaluyotLambertL1
import RiemannResearch.Analysis.ConreyBaluyotPrincipalBound
import RiemannResearch.Analysis.ConreyBaluyotMovingEulerTail
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotFlexibleScale
import RiemannResearch.Analysis.ConreyBaluyotProductTail
import RiemannResearch.Analysis.ConreyBaluyotProductHead
import RiemannResearch.Analysis.ConreyBaluyotSquareRootEnergy
import RiemannResearch.Analysis.ConreyBaluyotLogLogRows
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff
import RiemannResearch.Analysis.ActualMovingSlopeTwoDetector

/-!
# Centered energy beyond the square root by logarithmic factors

For σ = 1/2 + k/L and L = log T we can take the Mellin scale
y = √T · L / √(1 + log L) · (2 exp(k/2) / k).
The signed off-diagonal is controlled absolutely here. The same calculation
does not supply a fixed extra power of T throughout the moving range.

Source: Baluyot (2017), On the zeros of Riemann's zeta-function,
Theorem 1.2.1 and Chapter 3 for the analytic target and mollifier.
All bounds below use only the imported finite estimates.
-/
noncomputable section
open Complex Filter Set MeasureTheory
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def longScale (T : ℝ) (k : ℕ) : ℝ :=
  movingScale T 2 * (Real.log T / Real.sqrt (1 + Real.log (Real.log T))) *
    (2 * Real.exp ((k : ℝ) / 2) / k)

theorem longScale_bounds {T : ℝ} (hl : 1 ≤ Real.log T) {k : ℕ} (hk : 2 ≤ k) :
    movingScale T 2 ≤ longScale T k ∧
      longScale T k ≤ movingScale T 2 * Real.log T * Real.exp ((k : ℝ) / 2) := by
  have hl0 := zero_lt_one.trans_le hl
  have hs0 : 0 < movingScale T 2 := Real.exp_pos _
  have hs1 : 1 ≤ Real.sqrt (1 + Real.log (Real.log T)) := by
    simpa using Real.sqrt_le_sqrt (le_add_of_nonneg_right (Real.log_nonneg hl) :
      1 ≤ 1 + Real.log (Real.log T))
  have hs2 : Real.sqrt (1 + Real.log (Real.log T)) ≤ Real.log T := by
    rw [Real.sqrt_le_iff]
    exact ⟨hl0.le, (show 1 + Real.log (Real.log T) ≤ Real.log T by
      linarith only [Real.log_le_sub_one_of_pos hl0]).trans (le_self_pow₀ hl (by norm_num))⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hb : 1 ≤ 2 * Real.exp ((k : ℝ) / 2) / k := by
    rw [le_div_iff₀ hk0]
    linarith only [Real.add_one_le_exp ((k : ℝ) / 2)]
  have hc : 2 * Real.exp ((k : ℝ) / 2) / k ≤ Real.exp ((k : ℝ) / 2) := by
    rw [div_le_iff₀ hk0, mul_comm]
    exact mul_le_mul_of_nonneg_left hk' (by positivity)
  have ha : 1 ≤ Real.log T / Real.sqrt (1 + Real.log (Real.log T)) :=
    (le_div_iff₀ (zero_lt_one.trans_le hs1)).mpr (by simpa using hs2)
  exact ⟨(le_mul_of_one_le_right hs0.le ha).trans
    (le_mul_of_one_le_right (mul_nonneg hs0.le (zero_le_one.trans ha)) hb),
    mul_le_mul (mul_le_mul_of_nonneg_left (div_le_self hl0.le hs1) hs0.le)
      hc (zero_le_one.trans hb) (by positivity)⟩

theorem longScale_identity {T : ℝ} (ht : 0 < T) (hl : 1 ≤ Real.log T) {k : ℕ} (hk : 2 ≤ k) :
    longScale T k ^ 2 * (2 * movingSigma T k - 1) ^ 2 *
      (1 + Real.log (Real.log T)) = 16 * T * Real.exp k := by
  have hl0 := zero_lt_one.trans_le hl
  have hk0 : 0 < k := by omega
  have ha := Real.log_nonneg hl
  have he : (Real.exp ((k : ℝ) / 2)) ^ 2 = Real.exp k := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [show 2 * movingSigma T k - 1 = 2 * (k : ℝ) / Real.log T by unfold movingSigma; ring,
    longScale, mul_pow, mul_pow, movingScale_two_sq ht, div_pow, Real.sq_sqrt (by positivity),
    div_pow, mul_pow, he]
  field_simp
  ring

private theorem scale_length_bounds :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, (k : ℝ) / Real.log T ≤ 1 / 4 →
    ∀ y : ℝ, movingScale T 2 ≤ y → y ≤ movingScale T 2 * Real.log T * Real.exp (Real.log T / 8) →
      36 ≤ movingScale T 2 ∧ 1 ≤ scaleLength T y ∧
      (scaleLength T y : ℝ) ≤ 11 * y * Real.log T ∧
      (scaleLength T y : ℝ) * Real.log T ^ 2 ≤ T * Real.exp (-9 * (k : ℝ) / 8) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 24,
    (moving_ratio_tendsto_zero 5).eventually_le_const
      (by norm_num : (0 : ℝ) < 1/16)] with T ht hl hh
  intro k hq y ha hb
  have ht0 := zero_lt_one.trans ht
  have hl0 := Real.log_pos ht
  have hs : 36 ≤ movingScale T 2 := by
    unfold movingScale
    push_cast
    have h := Real.add_one_le_exp ((Real.log T - Real.log T / 2) / 2)
    rw [show Real.log T - Real.log T / 2 =
      (Real.log T - Real.log T / 2) / 2 + (Real.log T - Real.log T / 2) / 2 by ring,
      Real.exp_add]
    have h6 : 6 ≤ Real.exp ((Real.log T - Real.log T / 2) / 2) := by linarith only [h, hl]
    nlinarith only [h6]
  have hy : 1 ≤ y := (by linarith only [hs] : 1 ≤ movingScale T 2).trans ha
  have hy0 := zero_lt_one.trans_le hy
  have h1 := one_le_mul_of_one_le_of_one_le hy (show 1 ≤ Real.log T by linarith)
  have hlo : 10 * y * Real.log T ≤ (scaleLength T y : ℝ) := Nat.le_ceil _
  have hc : (scaleLength T y : ℝ) ≤ 11 * y * Real.log T := by
    unfold scaleLength
    linarith only [h1, Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * y * Real.log T)]
  have hn1 : (1 : ℝ) ≤ (scaleLength T y : ℝ) := by linarith only [h1, hlo]
  refine ⟨hs, Nat.one_le_cast.mp hn1, hc, ?_⟩
  have h11 : 11 ≤ Real.log T := by linarith only [hl]
  have hs0 : 0 < movingScale T 2 := Real.exp_pos _
  calc
    _ ≤ 11 * (movingScale T 2 * Real.log T * Real.exp (Real.log T / 8)) *
        Real.log T * Real.log T ^ 2 := by
      apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ Real.log T ^ 2)).trans
      gcongr
    _ ≤ Real.log T * (movingScale T 2 * Real.log T * Real.exp (Real.log T / 8)) *
        Real.log T * Real.log T ^ 2 := by gcongr
    _ = movingScale T 2 * Real.log T ^ 5 * Real.exp (Real.log T / 8) := by ring
    _ ≤ _ := by
      have he : Real.log T ^ 5 = Real.exp (5 * Real.log (Real.log T)) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hl0]
      rw [← mul_div_assoc, div_le_iff₀ hl0] at hh
      rw [div_le_iff₀ hl0] at hq
      rw [he, movingScale, ← Real.exp_add, ← Real.exp_add]
      conv_rhs => lhs; rw [← Real.exp_log ht0]
      rw [← Real.exp_add, Real.exp_le_exp]
      push_cast
      linarith only [hh, hq, hl0]

private theorem longScale_residue {T : ℝ} (ht : 1 < T) (hl : 1 ≤ Real.log T)
    {k N X : ℕ} (hk : 2 ≤ k) (hs : 1 / 2 < movingSigma T k) (hs1 : movingSigma T k < 1)
    (hy : 0 < longScale T k) (hw : 1 / 2 ≤ (weight (movingSigma T k) (longScale T k)).re)
    (hn : 1 ≤ N) (hnt : (N : ℝ) ≤ T) (hc : (N : ℝ) ≤ 11 * longScale T k * Real.log T)
    (hx : (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ)) :
    |residueRows T (movingSigma T k) (longScale T k) N (9 * N) X| ≤
      22695936 * Real.exp (-(k : ℝ)) := by
  have ht0 := zero_lt_one.trans ht
  have hl0 := Real.log_pos ht
  have hd : 1 ≤ (2 * movingSigma T k - 1) * Real.log T := by
    rw [show (2 * movingSigma T k - 1) * Real.log T = 2 * (k : ℝ) by
      unfold movingSigma
      field_simp
      ring]
    linarith only [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  apply (residueRows_loglog ht0 hl hs hs1.le hd hy hw hn hnt hc hx).trans_eq
  have he : Real.exp (-(k : ℝ)) = Real.exp (-2 * (k : ℝ)) * Real.exp k := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_assoc _ _ (1 + Real.log (Real.log T)), mul_assoc _ (longScale T k ^ 2),
    ← mul_assoc (longScale T k ^ 2), longScale_identity ht0 hl hk, he,
    ← moving_exponential_power ht]
  ring

private theorem scale_head_signed {T y z : ℝ} (ht : 8 ≤ T)
    {k N X : ℕ} (hy : 0 < y) (he : Real.exp (-2 * (k : ℝ)) ≤ z)
    (hs : 1 / 2 < movingSigma T k) (hs1 : movingSigma T k < 1)
    (hn : 1 ≤ N) (hnt : (N : ℝ) ≤ T) (hx : N * N ≤ X)
    (hlo : T * (N : ℝ) ≤ X) (hhi : (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ))
    (hf : firstPoleFactor (movingSigma T k) y N - 1 ≤
      16 * z) :
    (∫ t in T / 2..T, ‖productHead (movingSigma T k) y N X t‖ ^ 2) ≤
      128 * Real.pi * T * (64000 * z + 2 * residueRows T (movingSigma T k) y N (9*N) X) := by
  have ht0 : 0 < T := by linarith
  have ht1 : 1 < T := by linarith
  have hp := principalRows_at_strike ht1 hs hs1 hy hn hx hlo hhi
  have hj : 176 * ((9 * N : ℕ) : ℝ) / T ≤ 1584 := by
    rw [div_le_iff₀ ht0]
    push_cast
    linarith only [hnt]
  have hf0 := sub_nonneg.mpr (firstPoleFactor_lower hs hy hn)
  have herr := mul_le_mul_of_nonneg_right hj hf0
  apply (productHead_haar ht hs hs1.le hy hn hhi).trans
  rw [divisorShifts_decomp (by linarith : 2 ≤ T) _ _ _ hhi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hp, herr, hf, he, Real.exp_pos (-2 * (k : ℝ))]

def scaleConstant : ℝ := 2 * (128 * Real.pi * 64000) + 2704

/-- One-sided Haar comparison with the complete signed CRT term.
No bound on the off-diagonal is assumed. -/
theorem scaleEnergy_signed :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) / Real.log T ≤ 1 / 4 →
    ∀ y : ℝ, movingScale T 2 ≤ y → y ≤ movingScale T 2 * Real.log T * Real.exp (Real.log T / 8) →
    ∀ z : ℝ, Real.exp (-9 * (k : ℝ) / 8) ≤ z → z ≤ 1 →
      y ^ (-2 * ((k : ℝ) / Real.log T)) ≤ z →
      (scaleEnergy T k y ≤
        scaleConstant * T * z + 512 * Real.pi * T * scaleRows T k y) ∧
      1 / 2 ≤ (weight (movingSigma T k) y).re ∧ 1 ≤ scaleLength T y ∧
      (scaleLength T y : ℝ) ≤ T ∧ (scaleLength T y : ℝ) ≤ 11 * y * Real.log T ∧
      (eulerProductCut T (scaleLength T y) : ℝ) ≤ T * ((9 * scaleLength T y : ℕ) : ℝ) := by
  filter_upwards [scale_length_bounds, eventually_ge_atTop (8 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h ht hl
  intro k hk hq y hy hmax z hz he h1
  let N := scaleLength T y
  let X := eulerProductCut T N
  have ht1 : 1 < T := by linarith
  have ht2 : 2 ≤ T := by linarith
  have ht0 := zero_lt_one.trans ht1
  have hl0 := Real.log_pos ht1
  obtain ⟨hs0,hn,hc,hcut'⟩ := h k hq y hy hmax
  have hcut : (N : ℝ) * Real.log T ^ 2 ≤ T * z :=
    hcut'.trans (mul_le_mul_of_nonneg_left hz ht0.le)
  have hk0 : 0 < k := by omega
  have hs : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have hs1 : movingSigma T k < 1 := by unfold movingSigma; linarith only [hq]
  have hy36 := hs0.trans hy
  have hy0 : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hnt : (N : ℝ) ≤ T :=
    (le_mul_of_one_le_right (Nat.cast_nonneg N) (show 1 ≤ Real.log T ^ 2 from one_le_pow₀ hl)).trans
      (hcut.trans (mul_le_of_le_one_right ht0.le he))
  have hU : 1 / Real.log y ≤ (k : ℝ) / Real.log T := by
    have h0 : 1 < movingScale T 2 := by linarith only [hs0]
    apply (one_div_le_one_div_of_le (Real.log_pos h0)
      (Real.log_le_log (Real.exp_pos _) hy)).trans
    exact (movingScale_calibration ht1 (show 2 ≤ (2 : ℕ) from le_rfl)).2.1.trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) hl0.le)
  have hlo : 10 * y * Real.log T ≤ (N : ℝ) := Nat.le_ceil _
  obtain ⟨hw,hf⟩ := firstPole_at_scale ht1 hk hy36 hU hq hnt hlo
  have h2 : Real.exp (-2 * (k : ℝ)) ≤ z := by
    apply le_trans _ hz
    rw [Real.exp_le_exp]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hF : firstPoleFactor (movingSigma T k) y N - 1 ≤ 16 * z := by
    linarith only [hf, h1, h2]
  have hX := eulerProductCut_bounds ht2 (show 0 < (1 : ℕ) by decide) hn
  simp only [Nat.div_one, Nat.cast_one, mul_one] at hX
  have hx : N * N ≤ X := by
    have hm : (N : ℝ) * N ≤ (X : ℝ) :=
      (mul_le_mul_of_nonneg_right hnt (by positivity)).trans hX.2.1
    exact_mod_cast hm
  have hhi : (X : ℝ) ≤ T * ((9 * N : ℕ) : ℝ) := by
    push_cast
    exact hX.2.2.trans_eq (by ring)
  refine ⟨?_, hw, hn, hnt, hc, hhi⟩
  have hhead := scale_head_signed ht hy0 h2 hs hs1 hn hnt hx hX.2.1 hhi hF
  have hR (t : ℝ) (hi : t ∈ Icc (T / 2) T) :
      ‖weightedZetaTail (movingSigma T k) y N X t‖ ^ 2 ≤ 2704 * z := by
    apply (weightedZetaTail_sq_above_height ht2 hl hs hs1.le hi.1 hi.2 hy0 hn hnt).trans
    rw [div_le_iff₀ ht0]
    change (N : ℝ) * Real.log T ^ 2 ≤ _ at hcut
    linarith only [hcut]
  have hX1 : 1 ≤ X := (show 1 ≤ N * N from Nat.mul_pos hn hn).trans hx
  apply (cutoffEnergy_le_head ht0 hs hy1 hn hX1 hR).trans
  unfold scaleConstant scaleRows
  dsimp only
  unfold X N at hhead
  linarith only [hhead]

/-- A longer mollifier at every strike from two through one quarter of log T.
The constants and lower height threshold are independent of k. -/
theorem longScale_energy :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) / Real.log T ≤ 1 / 4 →
      scaleEnergy T k (longScale T k) ≤
        (2 * (128 * Real.pi * 100000000) + 2704) * T * Real.exp (-(k : ℝ)) := by
  filter_upwards [scaleEnergy_signed, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h ht hl
  intro k hk hq
  have hl0 := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hk0 : 0 < k := by omega
  have hs : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have hs1 : movingSigma T k < 1 := by unfold movingSigma; linarith only [hq]
  obtain ⟨hy,hmax⟩ := longScale_bounds hl hk
  have hy0 : 0 < longScale T k := (Real.exp_pos _).trans_le hy
  have h0 : 0 < movingScale T 2 := Real.exp_pos _
  have hmax' := hmax.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show (k : ℝ) / 2 ≤ Real.log T / 8 by linarith only [(div_le_iff₀ hl0).mp hq]))
      (by positivity))
  have h1 := Real.rpow_le_rpow_of_nonpos h0 hy
    (show -2 * ((k : ℝ) / Real.log T) ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  rw [squareRoot_calibration ht] at h1
  have hz : Real.exp (-9 * (k : ℝ) / 8) ≤ Real.exp (-(k : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨he,hw,hn,hnt,hc,hhi⟩ := h k hk hq _ hy hmax' _ hz (Real.exp_le_one_iff.mpr (by simp)) h1
  have hr : scaleRows T k (longScale T k) ≤ 22695936 * Real.exp (-(k : ℝ)) :=
    (le_abs_self _).trans (longScale_residue ht hl hk hs hs1 hy0 hw hn hnt hc hhi)
  apply he.trans
  unfold scaleConstant
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 512 * Real.pi * T),
    (by positivity : 0 < Real.pi * T * Real.exp (-(k : ℝ)))]

theorem longScale_moving_energy {B : ℝ} :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      scaleEnergy T k (longScale T k) ≤
        (2 * (128 * Real.pi * 100000000) + 2704) * T * Real.exp (-(k : ℝ)) := by
  filter_upwards [longScale_energy, eventually_gt_atTop (1 : ℝ),
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
      with T h ht hcap
  intro k hk hb
  rw [← mul_div_assoc] at hcap
  exact h k hk ((div_le_div_of_nonneg_right hb (Real.log_pos ht).le).trans hcap)

/-- The requested fixed power, retaining the signed remainder at every strike.
The second bound on the rows is fully absolute. -/
theorem nineSixteenths_signed :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) / Real.log T ≤ 1 / 4 →
      let y := T ^ (9 / 16 : ℝ)
      (scaleEnergy T k y ≤
        scaleConstant * T * Real.exp (-9 * (k : ℝ) / 8) + 512 * Real.pi * T * scaleRows T k y) ∧
      |scaleRows T k y| ≤ 6144 * Real.exp (Real.log T / 8 - 2 * k) *
        (2 * movingSigma T k - 1) := by
  filter_upwards [scaleEnergy_signed, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h ht hl
  intro k hk hq y
  have ht0 := zero_lt_one.trans ht
  have hl0 := Real.log_pos ht
  have hy : movingScale T 2 ≤ y := by
    unfold y movingScale
    rw [Real.rpow_def_of_pos ht0, Real.exp_le_exp]
    push_cast
    linarith only [hl0]
  have hmax : y ≤ movingScale T 2 * Real.log T * Real.exp (Real.log T / 8) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (show 0 ≤ movingScale T 2 from (Real.exp_pos _).le) hl)
        (Real.exp_pos _).le)
    unfold y movingScale
    rw [Real.rpow_def_of_pos ht0, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    linarith only [hl0]
  have hy0 : 0 < y := by unfold y; positivity
  have hpow : y ^ (-2 * ((k : ℝ) / Real.log T)) = Real.exp (-9 * (k : ℝ) / 8) := by
    rw [Real.rpow_def_of_pos hy0]
    unfold y
    rw [Real.log_rpow ht0]
    congr 1
    field_simp <;> ring
  have he : Real.exp (-9 * (k : ℝ) / 8) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨hE,hw,_⟩ := h k hk hq y hy hmax _ le_rfl he hpow.le
  refine ⟨hE, ?_⟩
  have hk0 : 0 < k := by omega
  have hs : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have hs1 : movingSigma T k ≤ 1 := by unfold movingSigma; linarith only [hq]
  have hy2 : y ^ 2 = T * Real.exp (Real.log T / 8) := by
    unfold y
    rw [Real.rpow_def_of_pos ht0, sq, ← Real.exp_add]
    conv_rhs => lhs; rw [← Real.exp_log ht0]
    rw [← Real.exp_add]
    congr 1
    ring
  unfold scaleRows
  dsimp only
  apply (residueRows_l1 ht0 hs hs1 hy0 hw _ _ _).trans_eq
  rw [hy2, sub_eq_add_neg (Real.log T / 8), Real.exp_add,
    ← neg_mul (2 : ℝ) (k : ℝ), ← moving_exponential_power ht]
  ring

/-- Here σ ≥ 9/14. This range does not include the near-line moving window. -/
theorem nineSixteenths_energy :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → Real.log T / 7 ≤ k →
      (k : ℝ) / Real.log T ≤ 1 / 4 →
      let y := T ^ (9 / 16 : ℝ)
      scaleEnergy T k y ≤
        (scaleConstant + 512 * Real.pi * 6144) * T * Real.exp (-9 * (k : ℝ) / 8) := by
  filter_upwards [nineSixteenths_signed, eventually_gt_atTop (0 : ℝ)] with T h ht
  intro k hk hk' hq y
  obtain ⟨he,hr⟩ := h k hk hq
  have hd : 2 * movingSigma T k - 1 ≤ 1 := by unfold movingSigma; linarith only [hq]
  have hb : Real.exp (Real.log T / 8 - 2 * k) ≤ Real.exp (-9 * (k : ℝ) / 8) :=
    Real.exp_le_exp.mpr (by linarith only [hk'])
  have ha : scaleRows T k y ≤ 6144 * Real.exp (-9 * (k : ℝ) / 8) :=
    (le_abs_self _).trans (hr.trans ((mul_le_of_le_one_right
      (by positivity : 0 ≤ 6144 * Real.exp (Real.log T / 8 - 2 * k)) hd).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num))))
  apply he.trans
  have hm := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 512 * Real.pi * T)
  unfold y at *
  linarith only [hm]

#print axioms scaleEnergy_signed
#print axioms longScale_identity
#print axioms longScale_energy
#print axioms longScale_moving_energy
#print axioms nineSixteenths_signed
#print axioms nineSixteenths_energy

end RiemannResearch.Analysis.ConreyBaluyot
