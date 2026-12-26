/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.ZeroSummability
import RiemannResearch.RH.WeilExplicitFormula.Tail.WindowCount
import RiemannResearch.RH.WeilExplicitFormula.RvM.LocalCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Absolute convergence of the localized Selberg series

This adapts the unit-window argument in Zeta23.WeilEF.zero_sum_inv_sq_gen
to squared multiplicities. In each window the square of the total count
bounds the sum of squares, so no spacing or simplicity assumption is needed.
-/

noncomputable section
open Filter Zeta23
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

def envelope (n : ℤ) : ℝ :=
  Real.log (|(n : ℝ)| + 3) ^ 2 / (1 + (n : ℝ) ^ 2)

theorem envelope_nonneg (n : ℤ) : 0 ≤ envelope n := by
  unfold envelope
  positivity

theorem summable_envelope : Summable envelope := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (show (1 : ℝ) < 3 / 2 by norm_num)).mul_left 32) ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (envelope_nonneg n)]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hn0 : (0 : ℝ) < |(n : ℝ)| := by linarith
  have hA : Real.log (|(n : ℝ)| + 3) ^ 2 ≤ 32 * |(n : ℝ)| ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_rpow_div (show (0 : ℝ) ≤ |(n : ℝ)| + 3 by positivity)
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 : (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) ≤ (4 * |(n : ℝ)|) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hn0.le, show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num] at h2
    calc
      _ ≤ ((|(n : ℝ)| + 3) ^ (1 / 4 : ℝ) / (1 / 4)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 _
      _ = 16 * (|(n : ℝ)| + 3) ^ (1 / 2 : ℝ) := by
        rw [div_pow, sq, ← Real.rpow_add (by positivity : (0 : ℝ) < |(n : ℝ)| + 3),
          show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
        ring
      _ ≤ _ := by linarith only [h2]
  have hB : 1 / (1 + (n : ℝ) ^ 2) ≤ |(n : ℝ)| ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hn0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs,
      one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  calc
    envelope n = Real.log (|(n : ℝ)| + 3) ^ 2 * (1 / (1 + (n : ℝ) ^ 2)) := by
      unfold envelope
      ring
    _ ≤ (32 * |(n : ℝ)| ^ (1 / 2 : ℝ)) * |(n : ℝ)| ^ (-2 : ℝ) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    _ = 32 * |(n : ℝ)| ^ (-(3 / 2 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hn0]; norm_num

private theorem multiplier_window {t : ℝ} {n : ℤ}
    (hl : (n : ℝ) < t) (hu : t ≤ (n : ℝ) + 1) :
    multiplier t ≤ 96 / (1 + (n : ℝ) ^ 2) := by
  have hs : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h : 3 - 2 * Real.sqrt 2 * Real.cos (t * Real.log 2) ≤ 6 := by
    linarith only [hs, mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (t * Real.log 2))
      (show 0 ≤ 2 * Real.sqrt 2 by positivity)]
  unfold multiplier
  apply (div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 1 / 4 + t ^ 2)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [WeilEF.one_add_sq_ge hl hu, sq_nonneg t]

/-- The actual quadratic spectral coefficients are summable unconditionally. -/
theorem summable_charge : Summable charge := by
  classical
  obtain ⟨A, hA, hloc⟩ := RvM.zeta_local_zero_count
  have lc : Tail.LocalCount (fun ρ : NontrivialZero => ρ.val.im)
      (fun ρ : NontrivialZero => zeroMult ρ.val) A :=
    Tail.LocalCount.ofWindowCount (zetaZeros zetaSeam) hA
      (fun t => by rw [zetaZeros_N]; exact hloc t)
  let κ : NontrivialZero → ℤ := fun ρ => WeilEF.key ρ.val.im
  refine summable_of_sum_le (c := 96 * A ^ 2 * ∑' n, envelope n) charge_nonneg fun s => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := s.image κ)
    (fun ρ hρ => Finset.mem_image_of_mem κ hρ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (summable_envelope.sum_le_tsum (s.image κ) (fun n _ => envelope_nonneg n))
    (show 0 ≤ 96 * A ^ 2 by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  let S := s.filter fun ρ => κ ρ = n
  let B := A * Real.log (|(n : ℝ)| + 3)
  have hw (ρ : NontrivialZero) (hρ : ρ ∈ S) :
      (n : ℝ) < ρ.val.im ∧ ρ.val.im ≤ (n : ℝ) + 1 := by
    rw [← (Finset.mem_filter.mp hρ).2]
    exact ⟨WeilEF.key_lt _, WeilEF.le_key_add_one _⟩
  have hm : (∑ ρ ∈ S, (zeroMult ρ.val : ℝ)) ≤ B := lc.window n S hw
  have hB : 0 ≤ B := (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)).trans hm
  have hp (ρ : NontrivialZero) (hρ : ρ ∈ S) :
      charge ρ ≤ 96 / (1 + (n : ℝ) ^ 2) * B * (zeroMult ρ.val : ℝ) := by
    have hle : (zeroMult ρ.val : ℝ) ≤ B :=
      (Finset.single_le_sum (f := fun i : NontrivialZero => (zeroMult i.val : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hρ).trans hm
    calc
      charge ρ ≤ (zeroMult ρ.val : ℝ) * B * multiplier ρ.val.im :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hle]) (Nat.cast_nonneg _))
          (multiplier_pos _).le
      _ ≤ (zeroMult ρ.val : ℝ) * B * (96 / (1 + (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (multiplier_window (hw ρ hρ).1 (hw ρ hρ).2) (by positivity)
      _ = _ := by ring
  calc
    (∑ ρ ∈ S, charge ρ) ≤ ∑ ρ ∈ S, 96 / (1 + (n : ℝ) ^ 2) * B * (zeroMult ρ.val : ℝ) :=
      Finset.sum_le_sum hp
    _ ≤ 96 / (1 + (n : ℝ) ^ 2) * B * B := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 96 * A ^ 2 * envelope n := by unfold envelope B; ring

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.summable_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms summable_charge

end RiemannResearch.Analysis.QuadraticSelbergWindow
