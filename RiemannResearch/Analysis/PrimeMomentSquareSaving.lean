/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeDiskSquareSaving
import RiemannResearch.Analysis.IntegerPrimeMomentCriterion

/-!
# Unconditional squared-radius gains for the actual factorial prime moments

At integer real centers the radius of the prime series eventually admits
every constant addition to (σ−1)². If those additions may be taken linear
with every fixed slope strictly below one, on cofinal centers depending on
the slope, the prime coefficient inequalities are equivalent to RH. The transfer uses
`IntegerPrimeMomentCriterion.disk_zero_free_iff_prime_radius`.
-/

noncomputable section
open Zeta23 Metric Filter
open scoped NNReal ENNReal
namespace RiemannResearch.Analysis.PrimeMomentSquareSaving

open IntegerPrimeDisks IntegerPrimeMomentCriterion FactorialPrimeMoments PrimeDiskSquareSaving

def savingRadius (c L : ℝ) : ℝ≥0 := ⟨Real.sqrt ((c - 1) ^ 2 + L), Real.sqrt_nonneg _⟩

private theorem radius_le_center {c L : ℝ} (hc : 1 ≤ c) (hL : L ≤ 2 * c - 1) :
    (savingRadius c L : ℝ) ≤ c := by
  apply (Real.sqrt_le_iff).2
  exact ⟨by linarith, by nlinarith⟩

theorem saving_bound_iff (n : ℕ) {L : ℝ} (hL : 0 ≤ L) (hc : L ≤ 2 * center n - 1) :
    rootGrowth (center n : ℂ) ≤ (savingRadius (center n) L : ℝ≥0∞)⁻¹ ↔
    ∀ z : ℂ, IsNontrivialZero z → (center n - 1) ^ 2 + L ≤ squareDistance (center n) z := by
  have h1 : 1 ≤ center n := by unfold center; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hR := radius_le_center h1 hc
  rw [rootGrowth_eq, ENNReal.inv_le_inv, ← disk_zero_free_iff_prime_radius n _ hR]
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro _
  rw [mem_ball, not_lt, squareDistance_eq_dist]
  change Real.sqrt ((center n - 1) ^ 2 + L) ≤ dist z (center n : ℂ) ↔ _
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg, Real.sq_sqrt (add_nonneg (sq_nonneg _) hL)]

/-- Each fixed nonnegative squared-radius gain holds for the factorial prime-power
coefficients at every sufficiently large integer center. -/
theorem eventually_prime_fixed_square_saving (L : ℝ) (hL : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop,
      rootGrowth (center n : ℂ) ≤ (savingRadius (center n) L : ℝ≥0∞)⁻¹ := by
  obtain ⟨C, hC⟩ := eventually_fixed_square_saving L hL
  obtain ⟨N, hN⟩ := exists_nat_gt (max C L)
  apply eventually_atTop.2
  refine ⟨N, ?_⟩
  intro n hn
  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcenter : C ≤ center n := by unfold center; linarith only [hN, hn', le_max_left C L]
  have hadd : L ≤ 2 * center n - 1 := by
    unfold center
    linarith only [hN, hn', le_max_right C L, Nat.cast_nonneg (α := ℝ) n]
  exact (saving_bound_iff n hL hadd).2 (hC _ hcenter)

private theorem slope_range {a : ℝ} (ha : 0 < a) (hb : a < 1) (n : ℕ) :
    0 ≤ a * center n ∧ a * center n ≤ 2 * center n - 1 := by
  have hs : 1 ≤ center n := by unfold center; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hs₀ := zero_le_one.trans hs
  refine ⟨mul_nonneg ha.le hs₀, ?_⟩
  have h := mul_le_mul_of_nonneg_right hb.le hs₀
  linarith only [h, hs]

/-- Subcritical linear squared-radius bounds at slope-dependent cofinal centers
are necessary and sufficient for the Riemann Hypothesis. -/
theorem cofinal_prime_linear_square_saving_iff_RH :
    (∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, ∃ n ≥ N,
      rootGrowth (center n : ℂ) ≤ (savingRadius (center n) (a * center n) : ℝ≥0∞)⁻¹) ↔
    RiemannHypothesis := by
  rw [← cofinal_linear_square_saving_iff_RH]
  constructor
  · intro h a ha hb N
    obtain ⟨n, hn, hg⟩ := h a ha hb N
    obtain ⟨hlo, hhi⟩ := slope_range ha hb n
    exact ⟨n, hn, (saving_bound_iff n hlo hhi).1 hg⟩
  · intro h a ha hb N
    obtain ⟨n, hn, hg⟩ := h a ha hb N
    obtain ⟨hlo, hhi⟩ := slope_range ha hb n
    exact ⟨n, hn, (saving_bound_iff n hlo hhi).2 hg⟩

/--
info: 'RiemannResearch.Analysis.PrimeMomentSquareSaving.cofinal_prime_linear_square_saving_iff_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_prime_linear_square_saving_iff_RH

end RiemannResearch.Analysis.PrimeMomentSquareSaving
