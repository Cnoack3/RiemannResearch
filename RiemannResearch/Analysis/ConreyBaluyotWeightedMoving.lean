/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotBoxTail
import RiemannResearch.Analysis.ConreyBaluyotMovingGain
import RiemannResearch.Analysis.ConreyBaluyotMovingCutoff
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMovingCore
import RiemannResearch.Analysis.ActualMovingSlopeTwoDetector
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.ConreyBaluyotWeightedBox

/-!
# The weighted moving bound from depth three

Use the exact factor H^(1−2σ) in the Abel tail. At the splitting point
H ≍ T^(1/2−1/k) √k log T exp(−k/2) it saves exp(−k) up to a bounded
factor. This is uniform for each fixed multiple of log log T.
The remaining positive power of T is explicit.

Source: the moving detector problem and the imported paired-tent bounds.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

def weightedDepth (T : ℝ) (k : ℕ) : ℝ :=
  T ^ (1 / 2 - 1 / (k : ℝ)) * Real.sqrt k * Real.log T * Real.exp (-(k : ℝ) / 2)

private theorem depth_large {B : ℝ} (_hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      Real.log T ^ 4 ≤ weightedDepth T k * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (moving_ratio_tendsto_zero (4 + 5/2 * B)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1/6)] with T ht hl1 h
  intro k hk hb
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [← mul_div_assoc, div_le_iff₀ hl] at h
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hi := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 3) hk'
  have he : Real.log T ^ 4 = Real.exp (4 * Real.log (Real.log T)) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hl]
  have hs : 1 ≤ Real.sqrt k :=
    (by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ k by linarith only [hk']))
  unfold weightedDepth
  trans T ^ (1 / 2 - 1 / (k : ℝ)) * 1 * 1 * Real.exp (-(k : ℝ) / 2) *
    Real.exp (-2 * (k : ℝ))
  · rw [mul_one, mul_one, he, Real.rpow_def_of_pos ht0, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    linarith only [h, hb, mul_le_mul_of_nonneg_left hi hl.le]
  · gcongr

private theorem square_strike {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, (k : ℝ) ≤ B * Real.log (Real.log T) →
      (k : ℝ) ^ 2 ≤ Real.log T := by
  have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hl.eventually_le_const
    (by positivity : (0 : ℝ) < 1 / B ^ 2)] with T ht h
  intro k hb
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans
  simp only [Function.comp_apply] at h
  rw [Real.exp_neg, Real.exp_log (Real.log_pos ht), ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.log_pos ht) (by positivity)] at h
  linarith only [h]

private theorem depth_decay {T : ℝ} (ht : 1 < T) (hl : 1 ≤ Real.log T)
    {k H : ℕ} (hk : 3 ≤ k) (hk2 : (k : ℝ) ^ 2 ≤ Real.log T)
    (hH : weightedDepth T k ≤ H) :
    (H : ℝ) ^ (1 - 2 * movingSigma T k) ≤ Real.exp 3 * Real.exp (-(k : ℝ)) := by
  have ht0 := zero_lt_one.trans ht
  have hl0 := Real.log_pos ht
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hs : 1 ≤ Real.sqrt k := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ k by linarith only [hk'])
  have hd : T ^ (1 / 2 - 1 / (k : ℝ)) * Real.exp (-(k : ℝ) / 2) ≤ (H : ℝ) := by
    apply le_trans _ hH
    unfold weightedDepth
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (le_mul_of_one_le_right
      (by positivity : 0 ≤ T ^ (1 / 2 - 1 / (k : ℝ))) hs).trans
      (le_mul_of_one_le_right (by positivity) hl)
  have hn : 1 - 2 * movingSigma T k ≤ 0 := by
    unfold movingSigma
    linarith only [div_pos hk0 hl0]
  apply (Real.rpow_le_rpow_of_nonpos (by positivity) hd hn).trans
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow ht0, Real.log_exp, ← Real.exp_add, Real.exp_le_exp]
  have he : (1 / 2 - 1 / (k : ℝ)) * Real.log T + -(k : ℝ) / 2 =
      Real.log T * (1 / 2 - 1 / (k : ℝ)) - k / 2 := by ring
  rw [he, show (Real.log T * (1 / 2 - 1 / (k : ℝ)) - k / 2) *
      (1 - 2 * movingSigma T k) = 2 - (k : ℝ) + (k : ℝ) ^ 2 / Real.log T by
    unfold movingSigma
    field_simp
    ring]
  linarith only [(div_le_one hl0).mpr hk2]

private theorem weighted_parameters {T : ℝ} (ht : 1 < T) (hl : 1 ≤ Real.log T)
    {k N : ℕ} (hn : 1 ≤ N) (hN : (N : ℝ) ≤ T)
    (hclip : (N : ℝ) ≤ 11 * movingScale T k * Real.log T) :
    (N : ℝ) * movingScale T k * (2 * movingSigma T k - 1) * reciprocalMass N ^ 2 *
      Real.exp (-(k : ℝ)) ≤ 88 * T * weightedDepth T k ^ 2 := by
  let y := movingScale T k
  let u := T ^ (1 / 2 - 1 / (k : ℝ))
  have hl0 := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hn0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hy0 : 0 < y := Real.exp_pos _
  have hr := reciprocalMass_nonneg N
  have hrec : reciprocalMass N ≤ 2 * Real.log T := by
    linarith only [reciprocalMass_le N, hl, Real.log_le_log hn0 hN]
  have heq : u ^ 2 * T = y ^ 2 := by
    unfold u y movingScale
    rw [Real.rpow_def_of_pos ht0, sq, sq]
    conv_lhs => rhs; rw [← Real.exp_log ht0]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hd : 2 * movingSigma T k - 1 = 2 * (k : ℝ) / Real.log T := by unfold movingSigma; ring
  rw [hd]
  trans 11 * y * Real.log T * y * (2 * (k : ℝ) / Real.log T) * (2 * Real.log T)^2 *
    Real.exp (-(k : ℝ))
  · change _ * y * _ * _ * _ ≤ _
    gcongr
  have he : Real.exp (-(k : ℝ) / 2) ^ 2 = Real.exp (-(k : ℝ)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  change _ ≤ 88 * T * (u * Real.sqrt k * Real.log T * Real.exp (-(k : ℝ) / 2)) ^ 2
  rw [mul_pow (u * Real.sqrt k * Real.log T), mul_pow (u * Real.sqrt k), mul_pow u,
    he, Real.sq_sqrt (Nat.cast_nonneg k)]
  apply le_of_eq
  calc
    _ = 88 * y ^ 2 * k * Real.log T ^ 2 * Real.exp (-(k : ℝ)) := by field_simp <;> ring
    _ = 88 * T * (u ^ 2 * k * Real.log T ^ 2 * Real.exp (-(k : ℝ))) := by
      rw [← heq]
      ring

private theorem weighted_tail_bound {T : ℝ} (ht : 1 < T) (hl : 1 ≤ Real.log T)
    {k H : ℕ} (hk : 3 ≤ k) (hk2 : (k : ℝ) ^ 2 ≤ Real.log T)
    (hy : 36 ≤ movingScale T k) (hn : 1 ≤ movingLength T k)
    (hN : (movingLength T k : ℝ) ≤ T)
    (hH : weightedDepth T k ≤ H) (hH1 : 1 ≤ H) :
    31680 * (T * H) ^ (-(2 * movingSigma T k)) * movingLength T k * movingScale T k *
        (2 * movingSigma T k - 1) * reciprocalMass (movingLength T k) ^ 2 ≤
      (31680 * 88 * Real.exp 3) * weightedDepth T k * Real.exp (-2 * (k : ℝ)) := by
  let N := movingLength T k
  let y := movingScale T k
  let σ := movingSigma T k
  let v := weightedDepth T k
  let A := (N : ℝ) * y * (2 * σ - 1) * reciprocalMass N ^ 2
  have ht0 := zero_lt_one.trans ht
  have hl0 := Real.log_pos ht
  have hy0 : 0 < y := Real.exp_pos _
  have hh0 : 0 < (H : ℝ) := Nat.cast_pos.mpr hH1
  have hv : 0 ≤ v := by unfold v weightedDepth; positivity
  have hδ : 0 ≤ 2 * σ - 1 := by
    unfold σ movingSigma
    linarith only [div_nonneg (Nat.cast_nonneg (α := ℝ) k) hl0.le]
  have ha : 0 ≤ A := by unfold A; positivity
  have hc : (N : ℝ) ≤ 11 * y * Real.log T := by
    have h : (N : ℝ) ≤ (⌈10 * y * Real.log T⌉₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have hh : 1 ≤ y * Real.log T :=
      one_le_mul_of_one_le_of_one_le (by unfold y; linarith only [hy]) hl
    linarith only [h, Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * y * Real.log T), hh]
  have hp : A * Real.exp (-(k : ℝ)) ≤ 88 * T * v ^ 2 :=
    weighted_parameters ht hl hn hN hc
  have hb : A * (H : ℝ) ^ (1 - 2 * σ) ≤ Real.exp 3 * (88 * T * (v * H)) := by
    calc
      _ ≤ A * (Real.exp 3 * Real.exp (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left (depth_decay ht hl hk hk2 hH) ha
      _ = Real.exp 3 * (A * Real.exp (-(k : ℝ))) := by ring
      _ ≤ Real.exp 3 * (88 * T * v ^ 2) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := by rw [sq]; change v ≤ _ at hH; gcongr
  rw [Real.mul_rpow ht0.le hh0.le, ← moving_exponential_power ht]
  rw [sub_eq_add_neg, Real.rpow_add hh0, Real.rpow_one] at hb
  apply le_of_mul_le_mul_right _ hh0
  have mult := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 31680 * T ^ (-(2 * σ)))
  unfold A N y σ v at mult
  linarith only [mult]

def weightedMovingConstant : ℝ :=
  15384 + 31680 * 88 * Real.exp 3 + 8 * (8 * Real.exp 2 + 8) + 32

theorem movingSeparated_weighted {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingSeparated T k| ≤ weightedMovingConstant * weightedDepth T k *
        Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingSeparated_error hB, movingPrefix_bound hB,
    depth_large hB, square_strike hB, movingLength_bounds hB, movingSharp_lengths hB,
    grid_firstPole_bound hB, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with T hm hp ha hsq hlen hs hf hl ht
  intro k hk hb
  have hk2 : 2 ≤ k := by omega
  obtain ⟨hy, hn, _, hN⟩ := hlen k hk2 hb
  obtain ⟨hσ, _, _, hy0, _, _, hx⟩ := hs k hk2 hb
  have hw := (hf k k hk2 le_rfl hb).1
  let v := weightedDepth T k
  let H := ⌈v⌉₊
  let z := Real.exp (-2 * (k : ℝ))
  have hz : 0 < z := Real.exp_pos _
  have hle : z ≤ 1 := Real.exp_le_one_iff.mpr (by
    linarith only [Nat.cast_nonneg (α := ℝ) k])
  have h4 : 1 ≤ Real.log T ^ 4 := one_le_pow₀ hl
  have hvz : Real.log T ^ 4 ≤ v * z := ha k hk hb
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_left (zero_le_one.trans (h4.trans hvz)) hz
  have hv : 1 ≤ v := (h4.trans hvz).trans (mul_le_of_le_one_right hv0 hle)
  have hH : v ≤ (H : ℝ) := Nat.le_ceil _
  have hH1 : 1 ≤ H := Nat.one_le_cast.mp (hv.trans hH)
  have hH2 : (H : ℝ) ≤ 2 * v := by unfold H; linarith only [hv, Nat.ceil_lt_add_one hv0]
  have hT : |movingResidueRows T k - movingPrefix T k H| ≤
      (31680 * 88 * Real.exp 3) * v * z := by
    unfold movingResidueRows movingPrefix
    dsimp only
    rcases le_total ⌊T * H⌋₊ (eulerProductCut T (movingLength T k)) with he|he
    · rw [min_eq_right he]
      exact (residueRows_weighted_box (zero_lt_one.trans ht) hσ hy0 hw _ hH1 he hx).trans
        (weighted_tail_bound ht hl hk (hsq k hb) hy hn hN hH hH1)
    · rw [min_eq_left he, sub_self, abs_zero]
      positivity
  have e1 := abs_le.mp (hm k hk2 hb)
  have e2 := abs_le.mp hT
  have e3 := abs_le.mp (hp k hk2 hb H)
  have h1 := mul_le_mul_of_nonneg_right hH2 (by positivity : 0 ≤ (8 * Real.exp 2 + 8) * z)
  have h2 := split_poles hl hk2 hσ hn hN
  have h3 := hle.trans (h4.trans hvz)
  change |movingSeparated T k| ≤ weightedMovingConstant * v * z
  unfold weightedMovingConstant
  unfold z at *
  rw [abs_le]
  constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, h1, h2, h3, hvz]

theorem movingEnergy_weighted {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingEnergy T k ≤
        (C + 1024 * Real.pi * weightedMovingConstant * weightedDepth T k) *
          T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨C,hC,h⟩ := movingEnergy_le_separated hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h, movingSeparated_weighted hB, eventually_gt_atTop (0 : ℝ)] with T he hs ht
  intro k hk hb
  apply (he k (by omega) hb).trans
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hs k hk hb)).2
    (by positivity : 0 ≤ 1024 * Real.pi * T)]

#print axioms movingSeparated_weighted
#print axioms movingEnergy_weighted

end RiemannResearch.Analysis.ConreyBaluyot
