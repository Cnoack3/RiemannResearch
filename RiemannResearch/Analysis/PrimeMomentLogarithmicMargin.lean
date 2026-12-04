/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeMomentSquareSaving
import RiemannResearch.Analysis.ClassicalPrimeDiskMargin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A cofinal unconditional logarithmic gain for the actual prime coefficients

At every integer center σ≥4 the full factorial prime-power coefficient growth
is at most 1/(σ−1+2E/log σ). The constant E is the positive classical
zero-free constant already established in the strong PNT formalization.
-/

noncomputable section
open Zeta23 Metric Filter
open scoped NNReal ENNReal
namespace RiemannResearch.Analysis.PrimeMomentLogarithmicMargin
open IntegerPrimeDisks IntegerPrimeMomentCriterion FactorialPrimeMoments
open PrimeDiskSquareSaving PrimeMomentSquareSaving ClassicalPrimeDiskMargin

def width (c : ℝ) := 2 * marginConstant / Real.log c

theorem width_nonneg {c : ℝ} (hc : 2 ≤ c) : 0 ≤ width c :=
  div_nonneg (mul_nonneg (by norm_num) margin_pos.le) (Real.log_nonneg (by linarith))

theorem center_two_le (n : ℕ) : 2 ≤ center n := by
  unfold center
  linarith only [Nat.cast_nonneg (α := ℝ) n]

def logRadius (n : ℕ) : ℝ≥0 := ⟨center n - 1 + width (center n), by
  linarith only [center_two_le n, width_nonneg (center_two_le n)]⟩

theorem width_le_half {c : ℝ} (hc : 4 ≤ c) : width c ≤ 1 / 2 := by
  unfold width
  rw [← sqrt_margin hc]
  apply margin_le_half
  apply (sq_le_sq₀ (by norm_num : 0 ≤ (2 : ℝ)) (Real.sqrt_nonneg c)).mp
  rw [Real.sq_sqrt (by linarith : 0 ≤ c)]
  calc
    (2 : ℝ) ^ 2 = 4 := by norm_num
    _ ≤ c := hc

/-- The logarithmic disk radius is at most the critical-line radius. -/
theorem logRadius_le_center_sub_half (n : ℕ) (hs : 4 ≤ center n) :
    (logRadius n : ℝ) ≤ center n - 1 / 2 := by
  change center n - 1 + width (center n) ≤ center n - 1 / 2
  linarith only [width_le_half hs]

/-- The full factorial prime-power series at every integer center `σ ≥ 4`
has limsup root growth at most `1 / (σ − 1 + 2E / log σ)`. -/
theorem logarithmic_factorial_prime_growth (n : ℕ) (hs : 4 ≤ center n) :
    rootGrowth (center n : ℂ) ≤ (logRadius n : ℝ≥0∞)⁻¹ := by
  have hR : (logRadius n : ℝ) ≤ center n := by
    linarith only [logRadius_le_center_sub_half n hs]
  rw [rootGrowth_eq, ENNReal.inv_le_inv, ← disk_zero_free_iff_prime_radius n _ hR]
  intro z hz hin
  have hd := (sq_lt_sq₀ (show 0 ≤ dist z (center n : ℂ) from dist_nonneg)
    (logRadius n).2).2 (mem_ball.mp hin)
  have hall := logarithmic_radius hs z hz
  rw [squareDistance_eq_dist] at hall
  exact (not_lt_of_ge hall) hd

/-- Every integer center `c = n + 2` satisfies the logarithmic coefficient bound.
The all-sign height exclusion supplies the two centers below four. -/
theorem logarithmic_factorial_prime_growth_all_centers (n : ℕ) :
    rootGrowth (center n : ℂ) ≤ (logRadius n : ℝ≥0∞)⁻¹ := by
  by_cases h : 4 ≤ center n
  · exact logarithmic_factorial_prime_growth n h
  have h₂ := center_two_le n
  have hw : width (center n) ≤ 1 := by
    unfold width
    rw [mul_div_assoc]
    linarith only [margin_le_half h₂]
  have hr : (logRadius n : ℝ) ≤ center n := by
    change center n - 1 + width (center n) ≤ center n
    linarith only [hw]
  rw [rootGrowth_eq, ENNReal.inv_le_inv, ← disk_zero_free_iff_prime_radius n _ hr]
  intro z hz hin
  have hd := (sq_lt_sq₀ dist_nonneg (logRadius n).property).mpr (mem_ball.mp hin)
  rw [real_center_dist_sq] at hd
  have hg := ActualZeroReciprocalConstant.twenty_lt_ordinate_sq
    (⟨z, hz⟩ : ActualZeroHorizontalEnergy.ActualZero)
  change 20 < z.im ^ 2 at hg
  have hr₂ := pow_le_pow_left₀ (logRadius n).property hr 2
  have hc₂ := pow_le_pow_left₀ (by linarith only [h₂] : 0 ≤ center n) (le_of_not_ge h) 2
  norm_num at hc₂
  linarith only [hd, hg, hr₂, hc₂, sq_nonneg (center n - z.re)]

/-- The logarithmic radius satisfies the finite-prime subradius restriction even
at the two integer centers below four. -/
theorem logRadius_le_center_sub_half_all_centers (n : ℕ) :
    (logRadius n : ℝ) ≤ center n - 1 / 2 := by
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hi := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hi
    norm_num at hi
    linarith only [hi]
  have hlog := hlog₂.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (center_two_le n))
  have hE : marginConstant < 1 / 14 :=
    RiemannResearch.NumberTheory.PrimeNumberTheorem.Quantitative.ClassicalRegion.EinIoo.2
  have hw : width (center n) ≤ 1 / 2 := by
    unfold width
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hlog)).2
    linarith only [hE, hlog]
  change center n - 1 + width (center n) ≤ center n - 1 / 2
  linarith only [hw]

/-- Equivalently, the guaranteed additive gain in squared radius is at least
2Eσ/log σ at every integer center σ≥4. -/
theorem logarithmic_factorial_prime_square_gain (n : ℕ) (hs : 4 ≤ center n) :
    rootGrowth (center n : ℂ) ≤
      (savingRadius (center n) (width (center n) * center n) : ℝ≥0∞)⁻¹ := by
  have h₀ := (by linarith only [hs] : 0 ≤ center n)
  have hlo := mul_nonneg (width_nonneg (center_two_le n)) h₀
  have hhi : width (center n) * center n ≤ 2 * center n - 1 := by
    have h := mul_le_mul_of_nonneg_right (width_le_half hs) h₀
    linarith only [h, hs]
  apply (saving_bound_iff n hlo hhi).2
  intro z hz
  exact logarithmic_square_saving hs z hz

/-- Every power with a fixed exponent below one eventually gives an
unconditional squared-radius gain at the integer centers. -/
theorem eventually_prime_every_power_below_one (a : ℝ) (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop,
      rootGrowth (center n : ℂ) ≤ (savingRadius (center n) ((center n) ^ a) : ℝ≥0∞)⁻¹ := by
  have hE : 0 < 2 * marginConstant := mul_pos (by norm_num) margin_pos
  have hlog := (isLittleO_log_rpow_rpow_atTop (s := 1 - a) (1 : ℝ) (sub_pos.mpr ha)).bound hE
  obtain ⟨C, hC⟩ := eventually_atTop.1 hlog
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 4)
  apply eventually_atTop.2
  refine ⟨N, ?_⟩
  intro n hn
  let c := center n
  have hN' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : 4 ≤ c := by dsimp [c, center]; linarith only [hN, hN', le_max_right C 4]
  have hCut : C ≤ c := by dsimp [c, center]; linarith only [hN, hN', le_max_left C 4]
  have hp : 0 < c := by linarith
  have hl : 0 < Real.log c := Real.log_pos (by linarith)
  have H := hC c hCut
  change ‖Real.log c ^ (1 : ℝ)‖ ≤ (2 * marginConstant)*‖c ^ (1 - a)‖ at H
  rw [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hl, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp _)] at H
  have hprod : c ^ (1 - a) * c ^ a = c := by
    rw [← Real.rpow_add hp, show 1 - a + a = 1 by ring, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hp.le a)
  rw [mul_assoc, hprod] at hmul
  have hgain : c ^ a ≤ width c * c := by
    unfold width
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    simpa only [mul_comm (Real.log c)] using hmul
  have hmax := mul_le_mul_of_nonneg_right (width_le_half hc) hp.le
  have hadd : c ^ a ≤ 2 * c - 1 := by linarith only [hgain, hmax, hc]
  apply (saving_bound_iff n (Real.rpow_nonneg hp.le a) hadd).2
  intro z hz
  exact (add_le_add (le_refl ((c - 1) ^ 2)) hgain).trans (logarithmic_square_saving hc z hz)

/--
info: 'RiemannResearch.Analysis.PrimeMomentLogarithmicMargin.logarithmic_factorial_prime_growth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logarithmic_factorial_prime_growth

end RiemannResearch.Analysis.PrimeMomentLogarithmicMargin
