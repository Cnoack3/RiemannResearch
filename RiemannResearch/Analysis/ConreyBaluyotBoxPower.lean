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

/-!
# The uniform half-exponent saving from depth three

For each fixed width the estimate applies at all sufficiently large real
heights, with no density or cancellation hypothesis.

Source: the moving detector problem and the finite identities in the imported modules.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.ConreyBaluyot

open ActualZeroOrdinate

theorem movingBoxCost_sqrt {T : ℝ} (hl : 20 ≤ Real.log T) {k : ℕ}
    (hy : 36 ≤ movingScale T k) (hn : 1 ≤ movingLength T k)
    (hN : (movingLength T k : ℝ) ≤ T) :
    Real.sqrt (movingBoxCost T k) ≤
      99 * T ^ (1 / 2 - 1 / (k : ℝ)) * Real.log T ^ 3 := by
  let N := movingLength T k
  let y := movingScale T k
  let L := Real.log T
  have hn0 : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have ht := hn0.trans_le hN
  have hl0 : 0 < L := by unfold L; linarith
  have hy0 : 0 < y := Real.exp_pos _
  have hclip : (N : ℝ) ≤ 11 * y * L := by
    have h : (N : ℝ) ≤ (⌈10 * y * L⌉₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    have h1 : 1 ≤ y * L :=
      one_le_mul_of_one_le_of_one_le (by unfold y; linarith) (by unfold L; linarith)
    linarith only [h, Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * y * L), h1]
  have hrec : 1 + reciprocalMass (2 * (9 * N)) ≤ 3 * L := by
    have h := reciprocalMass_le (2 * (9 * N))
    push_cast at h
    rw [← mul_assoc (2 : ℝ) 9 (N : ℝ), Real.log_mul (by norm_num) hn0.ne'] at h
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 * 9)
    unfold L
    linarith only [h, hh, hl, Real.log_le_log hn0 hN]
  have heq : (T ^ (1 / 2 - 1 / (k : ℝ))) ^ 2 * T = y ^ 2 := by
    unfold y movingScale
    rw [Real.rpow_def_of_pos ht, sq, sq]
    conv_lhs => rhs; rw [← Real.exp_log ht]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hR := reciprocalMass_nonneg (2 * (9 * N))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  unfold movingBoxCost boxCost
  rw [div_le_iff₀ ht]
  apply (mul_le_mul (pow_le_pow_left₀ hn0.le hclip 2)
    (pow_le_pow_left₀ (by positivity) hrec 4) (by positivity) (by positivity)).trans_eq
  unfold L
  linear_combination -9801 * Real.log T ^ 6 * heq

private theorem moving_absorb {B : ℝ} (_hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      Real.log T ^ 4 ≤ T ^ (1 / 2 - 1 / (k : ℝ)) * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (moving_ratio_tendsto_zero (4 + 2 * B)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1/6)] with T ht h
  intro k hk hb
  have hl := Real.log_pos ht
  rw [← mul_div_assoc, div_le_iff₀ hl] at h
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hi := div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 3) hk'
  have he : Real.log T ^ 4 = Real.exp (4 * Real.log (Real.log T)) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hl]
  rw [he, Real.rpow_def_of_pos (zero_lt_one.trans ht), ← Real.exp_add, Real.exp_le_exp]
  linarith only [h, hb, mul_le_mul_of_nonneg_left hi hl.le]


def halfPowerConstant : ℝ := 15384 + 400 * 99 + 4 * 101 * (8 * Real.exp 2 + 8) + 32

theorem movingSeparated_half_power {B : ℝ} (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      |movingSeparated T k| ≤ halfPowerConstant * T ^ (1 / 2 - 1 / (k : ℝ)) *
        Real.log T ^ 3 * Real.exp (-2 * (k : ℝ)) := by
  filter_upwards [movingSeparated_box_bound hB, moving_absorb hB, movingLength_bounds hB,
    movingSharp_lengths hB, Real.tendsto_log_atTop.eventually_ge_atTop 20,
    eventually_gt_atTop (1 : ℝ)] with T hm ha hlen hs hl ht
  intro k hk hb
  have hk2 : 2 ≤ k := by omega
  have hl1 : 1 ≤ Real.log T := by linarith only [hl]
  obtain ⟨hy, hn, _, hN⟩ := hlen k hk2 hb
  have hp := split_poles hl1 hk2 (hs k hk2 hb).1 hn hN
  have hr := movingBoxCost_sqrt hl hy hn hN
  let u := T ^ (1 / 2 - 1 / (k : ℝ))
  let z := Real.exp (-2 * (k : ℝ))
  have hz : 0 < z := Real.exp_pos _
  have hle : z ≤ 1 := Real.exp_le_one_iff.mpr (by
    linarith only [Nat.cast_nonneg (α := ℝ) k])
  have hL : 1 ≤ Real.log T ^ 3 := one_le_pow₀ hl1
  have h4 : 1 ≤ Real.log T ^ 4 := one_le_pow₀ hl1
  have hu : Real.log T ^ 4 ≤ u * Real.log T ^ 3 * z := by
    have ht0 := zero_lt_one.trans ht
    have hu0 : 0 ≤ u := by unfold u; positivity
    have hraw : Real.log T ^ 4 ≤ u * z := ha k hk hb
    linarith only [hraw, mul_le_mul_of_nonneg_left hL (mul_nonneg hu0 hz.le)]
  have h0 := hle.trans (h4.trans hu)
  have h1 := mul_le_mul_of_nonneg_right hr hz.le
  have hx : (Real.sqrt (movingBoxCost T k) + 2) * z ≤ 101 * u * Real.log T ^ 3 * z := by
    unfold u at *
    linarith only [h0, h1]
  apply (hm k hk hb).trans
  unfold boxLoss halfPowerConstant
  have h2 := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 8 * Real.exp 2 + 8)
  unfold u z at *
  linarith only [hu, h0, h1, h2, hp]

theorem movingSeparated_three :
    ∀ᶠ T : ℝ in atTop, |movingSeparated T 3| ≤
      halfPowerConstant * T ^ (1 / 6 : ℝ) * Real.log T ^ 3 * Real.exp (-6) := by
  filter_upwards [movingSeparated_half_power (by norm_num : (0 : ℝ) < 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 3] with T h hl
  have ht : 3 ≤ Real.log (Real.log T) := hl
  have he := h 3 le_rfl (by push_cast; linarith)
  norm_num at he
  exact he

theorem movingEnergy_half_power {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 3 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingEnergy T k ≤
        (C + 1024 * Real.pi * halfPowerConstant * T ^ (1 / 2 - 1 / (k : ℝ)) *
          Real.log T ^ 3) * T * Real.exp (-2 * (k : ℝ)) := by
  obtain ⟨C,hC,h⟩ := movingEnergy_le_separated hB
  refine ⟨C,hC,?_⟩
  filter_upwards [h, movingSeparated_half_power hB, eventually_gt_atTop (0 : ℝ)] with T he hs ht
  intro k hk hb
  apply (he k (by omega) hb).trans
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hs k hk hb)).2
    (by positivity : 0 ≤ 1024 * Real.pi * T)]

#print axioms movingSeparated_three
#print axioms movingSeparated_half_power
#print axioms movingEnergy_half_power

end RiemannResearch.Analysis.ConreyBaluyot
