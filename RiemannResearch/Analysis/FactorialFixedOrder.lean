/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FactorialPrimeMomentTail
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Basic

/-!
# A fixed Euler derivative order at large integer real centers

The full kth factorial prime moment is at most 2^(3−s) times its value at s=3.
Consequently its contribution disappears even after normalization by (s−1)^(k+1).
The same applies to every finite prime head, for any cutoff schedule.
This quantifies what an inspection at finitely many derivative orders can see.
-/

noncomputable section
open Filter
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.FactorialFixedOrder

open FactorialPrimeMomentTail

theorem moment_le_line_three {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    (∑' n : ℕ, term s k n) ≤ (∑' n : ℕ, term 3 k n)/(2:ℝ)^(s-3) := by
  have h (n : ℕ) : term s k n ≤ term 3 k n/(2:ℝ)^(s-3) := by
    rcases n with _ | n
    · simp [term]
    rcases n with _ | n
    · simp [term]
    rw [split_abscissa hs]
    apply div_le_div_of_nonneg_left (term_nonneg _ _ _) (by positivity)
    apply pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ))
    exact_mod_cast (show 2 ≤ n+1+1 by omega)
  have ht := (term_summable hs k).tsum_le_tsum h
    ((term_summable (s:=3) (by norm_num) k).div_const ((2:ℝ)^(s-3)))
  simpa only [tsum_div_const] using ht

theorem scaled_moment_tendsto_zero (k : ℕ) :
    Tendsto (fun s : ℕ => ((s:ℝ)-1)^(k+1) * (∑' n : ℕ, term s k n)) atTop (𝓝 0) := by
  let C := ∑' n : ℕ, term 3 k n
  have hC : 0 ≤ C := tsum_nonneg fun n => term_nonneg 3 k n
  have hlim : Tendsto (fun s : ℕ => (s:ℝ)^(k+1)/(2:ℝ)^s * (8*C)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_const_div_const_pow_of_one_lt (k+1) (by norm_num : 1 < (2:ℝ))).mul_const (8*C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with s hs
    have h₀ : 0 ≤ (s:ℝ)-1 := by
      have h₃ : (3:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    exact mul_nonneg (pow_nonneg h₀ _) (tsum_nonneg fun n => term_nonneg s k n)
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with s hs
    have h₀ : 0 ≤ (s:ℝ)-1 := by
      have h₃ : (3:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hpow := pow_le_pow_left₀ h₀ (sub_le_self (s:ℝ) (by norm_num : 0 ≤ (1:ℝ))) (k+1)
    have h := mul_le_mul hpow (moment_le_line_three hs k)
      (tsum_nonneg fun n => term_nonneg s k n) (pow_nonneg (Nat.cast_nonneg s) _)
    refine h.trans_eq ?_
    have he : (2:ℝ)^s = (2:ℝ)^(s-3) * 8 := by
      calc
        _ = (2:ℝ)^((s-3)+3) := by rw [show s-3+3=s by omega]
        _ = _ := by rw [pow_add]; norm_num
    rw [he]
    change (s:ℝ)^(k+1) * (C/(2:ℝ)^(s-3)) =
      (s:ℝ)^(k+1)/((2:ℝ)^(s-3)*8) * (8*C)
    field_simp
    <;> ring

/-- Every fixed order of the full signed prime coefficient recovers the pole term
as the real center tends to infinity. -/
theorem fixed_order_full_limit (k : ℕ) :
    Tendsto (fun s : ℕ => ((s:ℝ)-1)^(k+1)*fullCoefficient s k) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (scaled_moment_tendsto_zero k)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with s hs
  have hp : 0 < (s:ℝ)-1 := by
    have h₃ : (3:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  change 1 - ((s:ℝ)-1)^(k+1)*(∑' n : ℕ, term s k n) = _
  unfold fullCoefficient
  field_simp [hp.ne']
  <;> ring

/-- Any finite head, even with center-dependent cutoff, has the same fixed-order limit. -/
theorem fixed_order_head_limit (k : ℕ) (X : ℕ → ℕ) :
    Tendsto (fun s : ℕ => ((s:ℝ)-1)^(k+1)*headCoefficient s k (X s)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (fixed_order_full_limit k) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with s hs
    have h₀ : 0 ≤ (s:ℝ)-1 := by
      have h₃ : (3:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h₀ _)
    apply sub_nonneg.mp
    rw [head_sub_full_eq_tail hs]
    exact tsum_nonneg fun n => term_nonneg _ _ _
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with s hs
    have h₀ : 0 < (s:ℝ)-1 := by
      have h₃ : (3:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hhead : headCoefficient s k (X s) ≤ 1/((s:ℝ)-1)^(k+1) :=
      sub_le_self _ (Finset.sum_nonneg fun n _ => term_nonneg s k n)
    refine (mul_le_mul_of_nonneg_left hhead (pow_nonneg h₀.le _)).trans_eq ?_
    field_simp [h₀.ne']

/--
info: 'RiemannResearch.Analysis.FactorialFixedOrder.fixed_order_head_limit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_order_head_limit

end RiemannResearch.Analysis.FactorialFixedOrder
