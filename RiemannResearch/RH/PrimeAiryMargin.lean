/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryStride
import RiemannResearch.RH.LegalTailPrimeMoments
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.Analysis.PrimeMomentBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.RH.Burnol.PrimeMomentCapacity

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

/-!
# A uniform margin from a polynomial budget

The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/airy.html#pinning
and /primes.html#law. A polynomial bound for the absolute deficit suffices.
An elementary comparison covers all orders up to 42 and every center at
least the cube root of the order. No numerical search over primes is used.
-/

def radiusRatio (s : ℕ) := testRadius s / ((s:ℝ)-1)

theorem ratio_bounds {s : ℕ} (hs : 3 ≤ s) :
    1 ≤ radiusRatio s ∧ radiusRatio s ^ 2 = (s:ℝ)/((s:ℝ)-1) := by
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hd : 0 < (s:ℝ) - 1 := by linarith
  have hp : 0 < (s:ℝ)^2-s := by nlinarith
  unfold radiusRatio testRadius
  constructor
  · rw [le_div_iff₀ hd, one_mul, Real.le_sqrt hd.le hp.le]
    nlinarith
  · rw [div_pow, Real.sq_sqrt hp.le]
    field_simp

theorem deficit_stride {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    deficit s (testRadius s) k = (1 - strideMass s (k+1)) * radiusRatio s ^ (k+1) := by
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hr : 0 < testRadius s := Real.sqrt_pos.mpr (by nlinarith)
  have hd : 0 < (s:ℝ) - 1 := by linarith
  rw [strideMass_identity hs hr, mul_assoc, ← mul_pow, radiusRatio,
    div_mul_div_cancel₀ hr.ne', div_self hd.ne', one_pow, mul_one]

theorem signal_stride {s j : ℕ} (hs : 3 ≤ s) (hj : 0 < j) :
    signal s j ≤ Real.log (1 + radiusRatio s ^ j) := by
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hm : 0 ≤ strideMass s j := by
    unfold strideMass
    apply mul_nonneg (pow_nonneg (by linarith) _)
    apply Finset.sum_nonneg
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2.one_lt
    have hl := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp'.le)
    positivity
  have hpos := pow_nonneg (zero_le_one.trans (ratio_bounds hs).1) j
  rw [signal, if_neg hj.ne', deficit_stride hs, Nat.sub_add_cancel hj]
  exact Real.log_le_log (by positivity) (add_le_add le_rfl
    (max_le (by nlinarith only [mul_nonneg hm hpos]) hpos))

theorem signal_linear {s j : ℕ} (hs : 3 ≤ s) (hj : 0 < j) :
    signal s j ≤ Real.log 2 + (j:ℝ) * Real.log (radiusRatio s) := by
  have h := (ratio_bounds hs).1
  have hp := one_le_pow₀ h (n := j)
  have hr : 0 < radiusRatio s := by linarith
  apply (signal_stride hs hj).trans
  rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

private theorem small_log {r : ℝ} (hr : 0 < r) (h : r ^ 2 ≤ 3 / 2) :
    Real.log r < 205 / 1000 := by
  have h1 : r < (1 + (205 / 1000)/20:ℝ)^20 := by
    have hh : (3 / 2:ℝ) < ((1 + (205 / 1000)/20:ℝ)^20)^2 := by norm_num
    exact lt_of_not_ge fun hn => (h.trans_lt hh).not_ge (pow_le_pow_left₀ (by positivity) hn 2)
  have h2 := Real.log_lt_log hr h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + (205 / 1000)/20 by norm_num)
  norm_num at h2 h3
  linarith

private theorem logTwo : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]

private theorem short_signal {s j : ℕ} {x : ℝ} (hs : 3 ≤ s) (hj : 0 < j)
    (hx : 1 ≤ x) (hu : x ≤ 7 / 2) (he : x ^ 3 = (j : ℝ)) :
    signal s j < 4 / 5 * x^2 := by
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨hr,hr2⟩ := ratio_bounds hs
  have ht : radiusRatio s ^ 2 ≤ 3 / 2 := by
    rw [hr2, div_le_iff₀ (by linarith : (0:ℝ)<s-1)]
    linarith
  by_cases ho : j = 1
  · subst j
    have ha := signal_stride hs (show 0 < 1 by omega)
    rw [pow_one] at ha
    have hl : Real.log (1 + radiusRatio s) ≤ Real.log (2 * (89/80)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (by norm_num) (by norm_num)] at hl
    have he' := Real.log_le_log (by norm_num : (0:ℝ) < 89/80)
      (by norm_num : (89/80:ℝ) ≤ (1 + 10684/4000000)^40)
    rw [Real.log_pow] at he'
    norm_num at he'
    nlinarith only [ha, hl, he', Real.log_two_lt_d9,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1+10684/4000000),
      one_le_pow₀ hx (n := 2)]
  · have hj2 : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    have hi : 5/4 ≤ x := by
      by_contra! hl
      have hh := pow_le_pow_left₀ (by linarith : 0 ≤ x) hl.le 3
      linarith
    have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hi))
      (show 0 ≤ x+1 by linarith)
    have hl := mul_le_mul_of_nonneg_left (small_log (by linarith) ht).le (Nat.cast_nonneg j)
    nlinarith only [signal_linear hs hj, hl, logTwo, he, hp, hi, sq_nonneg (x-5/4)]

private theorem long_log {x d : ℝ} (hx : 7 / 2 ≤ x) (hd : |d| ≤ 16 * x ^ 4) :
    Real.log (1 + |d|) < 4 / 5 * x^2 := by
  have h : 0 < x/4 := by linarith
  have hm : 1 + |d| ≤ 2^13 * (x/4)^4 := by
    nlinarith only [hd, one_le_pow₀ (show 1 ≤ x by linarith) (n := 4)]
  have hl := Real.log_le_log (by positivity) hm
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  nlinarith only [hl, Real.log_le_sub_one_of_pos h, hx, sq_nonneg (x-7/2), Real.log_two_lt_d9]

theorem log_ratio_bound {s : ℕ} (hs : 3 ≤ s) :
    2 * Real.log (radiusRatio s) ≤ 1 / ((s:ℝ)-1) := by
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hd : 0 < (s:ℝ)-1 := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < radiusRatio s ^ 2 from
    pow_pos (lt_of_lt_of_le zero_lt_one (ratio_bounds hs).1) _)
  rw [Real.log_pow, (ratio_bounds hs).2, Nat.cast_ofNat] at ht
  exact ht.trans_eq (by field_simp; ring)

private theorem large_center {s j : ℕ} {x : ℝ} (hs : 3 ≤ s) (hj : 0 < j)
    (hx : 7 / 2 ≤ x) (hu : x ≤ s) (he : x ^ 3 = (j : ℝ)) :
    signal s j < 4 / 5 * x^2 := by
  have h := (le_div_iff₀ (by linarith : 0 < (s:ℝ)-1)).mp (log_ratio_bound hs)
  have hh : 0 ≤ Real.log (radiusRatio s) := Real.log_nonneg (ratio_bounds hs).1
  have hu' : x * Real.log (radiusRatio s) ≤ 7 / 10 := by
    nlinarith only [h, mul_le_mul_of_nonneg_right (show 2*x ≤ (14/5)*((s:ℝ)-1) by linarith) hh]
  have ha := signal_linear hs hj
  rw [← he] at ha
  nlinarith only [ha, logTwo, mul_le_mul_of_nonneg_right hu' (sq_nonneg x),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7 / 2) hx 2]

theorem cube_coordinates {j : ℕ} (hj : 0 < j) :
    ∃ x : ℝ, 1 ≤ x ∧ x^3 = (j:ℝ) ∧ x^2 = (j:ℝ)^(2 / 3:ℝ) := by
  refine ⟨(j:ℝ)^(1 / 3:ℝ), Real.one_le_rpow (by exact_mod_cast hj) (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  · rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num

/-- No prime estimate is needed when j ≤ s³. -/
theorem height_through_cube {s j : ℕ} (hs : 3 ≤ s) (hjs : j ≤ s ^ 3) :
    height s j ≤ -(1 / 5 : ℝ) * (j : ℝ) ^ (2 / 3 : ℝ) := by
  rcases j.eq_zero_or_pos with hj|hj
  · simp [height, signal, hj, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  obtain ⟨x,hx,he,hp⟩ := cube_coordinates hj
  have hle : x ≤ (s : ℝ) := by
    have hc : x ^ 3 ≤ (s : ℝ) ^ 3 := he.le.trans (by exact_mod_cast hjs)
    by_contra! h
    exact (not_lt_of_ge hc) (pow_lt_pow_left₀ h (by positivity) (by decide))
  have h : signal s j < 4 / 5 * x ^ 2 := by
    rcases le_total x (7 / 2) with h|h
    · exact short_signal hs hj hx h he
    · exact large_center hs hj h hle he
  rw [height, ← hp]
  linarith only [h]

def PolynomialBudget : Prop :=
  ∀ s : ℕ, 3 ≤ s → ∀ k : ℕ, 0 < k → |deficit s (testRadius s) k| ≤ 16 * (s:ℝ)^4

theorem signal_margin (hp : PolynomialBudget) {s j : ℕ} (hs : 3 ≤ s) (hj : 0 < j) :
    signal s j < 4 / 5 * (j:ℝ)^(2 / 3:ℝ) := by
  obtain ⟨x,hx,he,hp2⟩ := cube_coordinates hj
  rw [← hp2]
  rcases le_or_gt x (7 / 2) with hu|hu
  · exact short_signal hs hj hx hu he
  rcases le_or_gt x (s:ℝ) with h|h
  · exact large_center hs hj hu.le h he
  have hj' : 1 < (j:ℝ) := by
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7 / 2) hu.le 3]
  have hj2 : 1 < j := by exact_mod_cast hj'
  rw [signal, if_neg hj.ne']
  apply lt_of_le_of_lt (Real.log_le_log (by positivity)
    (add_le_add le_rfl (max_le (le_abs_self _) (abs_nonneg _))))
  exact long_log hu.le ((hp s hs (j-1) (by omega)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le 4) (by norm_num)))

theorem strict_height (hp : PolynomialBudget) {s j : ℕ} (hs : 3 ≤ s) (hj : 0 < j) :
    height s j < -(1 / 5:ℝ) * (j:ℝ)^(2 / 3:ℝ) := by
  unfold height
  linarith only [signal_margin hp hs hj]

theorem height_margin (hp : PolynomialBudget) (s : ℕ) (hs : 3 ≤ s) (j : ℕ) :
    height s j ≤ -(1 / 5:ℝ) * (j:ℝ)^(2 / 3:ℝ) := by
  by_cases h : j = 0
  · simp [height, signal, h, Real.zero_rpow (by norm_num : (2 / 3:ℝ) ≠ 0)]
  exact (strict_height hp hs (Nat.pos_of_ne_zero h)).le

end RiemannResearch.RH.Burnol.PrimeAiryGrid
