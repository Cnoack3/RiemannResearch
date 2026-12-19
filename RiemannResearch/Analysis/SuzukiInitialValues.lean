/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.SuzukiCalibration
import RiemannResearch.Analysis.SuzukiProbeDensity
import RiemannResearch.Analysis.SuzukiEntropy
import RiemannResearch.Analysis.SuzukiTailMass
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial values for the Suzuki calibration

Suzuki, https://arxiv.org/html/2612.17242v1, §1.1 and proof of Theorem 7.2,
gives the xi normalization and identifies the initial components.
Here we work on the real half-line s > 1. The gamma estimates use
log convexity and Mathlib's discrete Stirling sequence. No asymptotic
input or assumption on zeros is needed for these real estimates.
-/

set_option autoImplicit false
noncomputable section
namespace RiemannResearch.Analysis.SuzukiTailMass

open Real Set

private theorem gamma_step {x : ℝ} (hx : 0 < x) :
    log (Gamma (x + 1)) = log (Gamma x) + log x := by
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_comm]

private theorem gamma_integer {n : ℕ} (hn : 0 < n) :
    log (Gamma n) ≤ ((n : ℝ) - 1/2) * log n - n + 1 := by
  have hp : 0 < (n : ℝ) := by positivity
  have hs : log (Stirling.stirlingSeq n) ≤ log (Stirling.stirlingSeq 1) := by
    cases n with
    | zero => omega
    | succ k => exact Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.log_stirlingSeq_formula, Stirling.log_stirlingSeq_formula,
    log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne', log_div hp.ne' (exp_pos _).ne'] at hs
  norm_num [Real.log_div, Real.log_exp] at hs
  have he := gamma_step hp
  rw [Gamma_nat_eq_factorial] at he
  linarith

/-- Interpolate the discrete upper bound on the log scale. -/
theorem gamma_envelope {x : ℝ} (hx : 1 ≤ x) :
    log (Gamma x) ≤ (x - 1/2) * log x - x + 2 := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have h0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hu : x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj : log (Gamma x) ≤ log (Gamma n) + (x - n) * log n := by
    rcases hl.eq_or_lt with he | he
    · rw [he, sub_self, zero_mul, add_zero]
    have h := BohrMollerup.f_add_nat_le convexOn_log_Gamma
      (fun {_} h => gamma_step h) (Nat.ne_of_gt hn)
      (sub_pos.mpr he) (show x - n ≤ 1 by linarith)
    simpa only [Function.comp_apply, show (n : ℝ) + (x - n) = x by ring] using h
  linarith only [hj, gamma_integer hn, hu,
    mul_le_mul_of_nonneg_left (log_le_log h0 hl) (show 0 ≤ x - 1/2 by linarith)]

theorem gamma_log_slope {x : ℝ} (hx : 0 < x) :
    deriv (log ∘ Gamma) x ≤ log x := by
  have hd := (Real.differentiableOn_Gamma_Ioi.differentiableAt (isOpen_Ioi.mem_nhds hx))
  have h := convexOn_log_Gamma.deriv_le_slope hx (show 0 < x+1 by linarith)
    (show x < x+1 by linarith) (hd.log (Gamma_pos_of_pos hx).ne')
  simpa [slope_def_field, gamma_step hx] using h

/-- Real restriction of the Riemann zeta function. -/
def probeZeta (s : ℝ) : ℝ := (riemannZeta s).re

private theorem zeta_sum {s : ℝ} (hs : 1 < s) :
    probeZeta s = ∑' n : ℕ, 1 / ((n : ℝ)+1) ^ s := by
  have h : riemannZeta s = ((∑' n : ℕ, 1 / ((n : ℝ)+1) ^ s : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  rw [probeZeta, h, Complex.ofReal_re]

private theorem zeta_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => 1 / ((n : ℝ)+1) ^ s) := by
  simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)

theorem probeZeta_pos {s : ℝ} (hs : 1 < s) : 0 < probeZeta s := by
  rw [zeta_sum hs]
  exact (zeta_summable hs).tsum_pos (fun n => by positivity) 0 (by norm_num)

theorem probeZeta_anti : AntitoneOn probeZeta (Ioi 1) := by
  intro x hx y hy h
  rw [zeta_sum hx, zeta_sum hy]
  exact (zeta_summable hy).tsum_le_tsum (fun n =>
    one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by simp) h)) (zeta_summable hx)

theorem probeZeta_deriv {s : ℝ} (hs : 1 < s) :
    DifferentiableAt ℝ probeZeta s ∧ deriv probeZeta s ≤ 0 := by
  have h : (s : ℂ) ≠ 1 := by exact_mod_cast hs.ne'
  refine ⟨(differentiableAt_riemannZeta h).hasDerivAt.real_of_complex.differentiableAt, ?_⟩
  rw [← derivWithin_of_isOpen isOpen_Ioi (show s ∈ Ioi 1 from hs)]
  exact probeZeta_anti.derivWithin_nonpos

/-- Logarithmic expression for xi on s > 1. -/
def probeLogXi (s : ℝ) : ℝ :=
  log s + log (s-1) - log 2 - s/2 * log π +
    log (Gamma (s/2)) + log (probeZeta s)

/-- The real xi function divided by a fixed positive normalizer. -/
def normalizedXi (b s : ℝ) : ℝ := exp (probeLogXi s) / b

theorem normalizedXi_formula {s : ℝ} (hs : 1 < s) (b : ℝ) :
    normalizedXi b s =
      s * (s-1) / 2 * π ^ (-(s/2)) * Gamma (s/2) * probeZeta s / b := by
  have hp : 0 < s := by linarith
  unfold normalizedXi probeLogXi
  rw [exp_add, exp_add, exp_sub, exp_sub, exp_add, exp_log hp, exp_log (by linarith),
    exp_log (by norm_num), exp_log (Gamma_pos_of_pos (by positivity)), exp_log (probeZeta_pos hs),
    Real.rpow_def_of_pos pi_pos, mul_neg, Real.exp_neg, mul_comm (log π)]
  ring

theorem shifted_gamma_envelope {T : ℝ} (ht : 2 ≤ T) :
    log (Gamma ((exp T + 1/2)/2)) ≤
      (exp T / 2 - 1/4) * (T - log 2) - exp T / 2 + 2 := by
  have hp := exp_pos T
  have hx : 1 ≤ (exp T + 1/2)/2 := by linarith [Real.add_one_le_exp T]
  have hl := Real.log_le_sub_one_of_pos
    (show 0 < ((exp T + 1/2)/2) / (exp T/2) by positivity)
  rw [log_div (by positivity) (by positivity), log_div hp.ne' (by norm_num), log_exp] at hl
  have h : ((exp T + 1/2)/2) / (exp T/2) - 1 = 1 / (2 * exp T) := by
    field_simp
    ring
  rw [h] at hl
  have he : (exp T / 2) * (1 / (2 * exp T)) = 1/4 := by field_simp; norm_num
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ exp T / 2 - 1/4 by linarith)
  linarith only [hm, he, gamma_envelope hx, show 0 ≤ 1 / (2 * exp T) by positivity]

/-- A uniform (deliberately coarse) constant for real s ≥ 3. -/
def initialConstant (b : ℝ) : ℝ := 2 + log (probeZeta 2) - log b

theorem normalizedXi_upper {T b : ℝ} (ht : 2 ≤ T) (hb : 0 < b) :
    log (normalizedXi b (exp T + 1/2)) ≤
      leadingGain (4 * π) T + 7 * T / 4 + initialConstant b := by
  have hy := exp_pos T
  have hs : 2 ≤ exp T + 1/2 := by linarith [Real.add_one_le_exp T]
  have hz := Real.log_le_log (probeZeta_pos (show 1 < exp T + 1/2 by linarith))
    (probeZeta_anti (show 1 < (2 : ℝ) by norm_num) (show 1 < exp T + 1/2 by linarith) hs)
  have hp : 0 < exp T + 1/2 - 1 := by linarith
  have h := Real.log_le_log (mul_pos (show 0 < exp T + 1/2 by positivity) hp)
    (show (exp T + 1/2) * (exp T + 1/2 - 1) ≤ exp T * exp T by nlinarith)
  rw [log_mul (by positivity) hp.ne', log_mul hy.ne' hy.ne', log_exp] at h
  have he : log (2 * exp T / (4 * π)) = T - log 2 - log π := by
    rw [show 2 * exp T / (4 * π) = exp T / 2 / π by ring,
      log_div (by positivity) pi_pos.ne', log_div hy.ne' (by norm_num), log_exp]
  unfold normalizedXi initialConstant leadingGain
  rw [log_div (exp_pos _).ne' hb.ne', log_exp, he]
  unfold probeLogXi
  linarith only [shifted_gamma_envelope ht, hz, h, log_nonneg (show 1 ≤ π by
    linarith [Real.pi_gt_three]), log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

private theorem gamma_lower {x : ℝ} (hx : 1 < x) :
    log (x - 1) ≤ deriv (log ∘ Gamma) x := by
  have h0 : 0 < x := by linarith
  have hp := sub_pos.mpr hx
  have hd := Real.differentiableOn_Gamma_Ioi.differentiableAt (isOpen_Ioi.mem_nhds h0)
  have h := convexOn_log_Gamma.slope_le_deriv hp h0 (by linarith)
    (hd.log (Gamma_pos_of_pos h0).ne')
  have he := gamma_step hp
  rw [sub_add_cancel] at he
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, he,
    show x - (x - 1) = 1 by ring, div_one] at h
  linarith

private theorem term_lower {x s h : ℝ} (hx : 1 ≤ x) (hs : 3 ≤ s) (hh : 0 < h) :
    1 / x ^ s - h * (1 / x ^ (2 : ℝ)) ≤ 1 / x ^ (s+h) := by
  have hp : 0 < x := by linarith
  have hm : log x * (1 / x ^ s) ≤ 1 / x ^ (2 : ℝ) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ x * x ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos hp]) (by positivity)
      _ = x ^ (3 : ℝ) := by norm_num; ring
      _ ≤ _ := rpow_le_rpow_of_exponent_le hx hs
  have hn : 1 - h * log x ≤ (x ^ h)⁻¹ := by
    rw [rpow_def_of_pos hp, ← exp_neg]
    linarith [Real.add_one_le_exp (-(log x * h))]
  rw [rpow_add hp, show 1 / (x ^ s * x ^ h) = 1 / x ^ s * (x ^ h)⁻¹ by ring]
  have h1 := mul_le_mul_of_nonneg_left hn (show 0 ≤ 1 / x ^ s by positivity)
  linarith only [h1, mul_le_mul_of_nonneg_left hm hh.le]

private theorem zeta_lower {s : ℝ} (hs : 3 ≤ s) :
    -probeZeta 2 ≤ deriv probeZeta s := by
  have hp : 1 < s := by linarith
  apply ge_of_tendsto (probeZeta_deriv hp).1.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  rw [smul_eq_mul, le_inv_mul_iff₀ hh]
  have hu : 1 < s + h := by linarith
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hsum := ((zeta_summable hp).sub ((zeta_summable h2).mul_left h)).tsum_le_tsum
    (fun n => term_lower (by simp) hs hh) (zeta_summable hu)
  rw [((zeta_summable hp).tsum_sub ((zeta_summable h2).mul_left h)), tsum_mul_left] at hsum
  rw [zeta_sum h2, zeta_sum hu, zeta_sum hp]
  linarith only [hsum]

private theorem zeta_one {s : ℝ} (hs : 1 < s) : 1 ≤ probeZeta s := by
  rw [zeta_sum hs]
  simpa using (zeta_summable hs).le_tsum 0 (fun n _ => by positivity)

theorem probeLogXi_derivative {s : ℝ} (hs : 1 < s) :
    HasDerivAt probeLogXi
      (1/s + 1/(s-1) - 1/2 * log π + deriv (log ∘ Gamma) (s/2) * (1/2) +
        deriv probeZeta s / probeZeta s) s := by
  have hp : 0 < s := by linarith
  have hx : 0 < s/2 := by positivity
  have hd := Real.differentiableOn_Gamma_Ioi.differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hg : DifferentiableAt ℝ (log ∘ Gamma) (s/2) := hd.log (Gamma_pos_of_pos hx).ne'
  have h := hasDerivAt_id' s
  have h1 := (((h.log hp.ne').add ((h.sub_const 1).log (sub_pos.mpr hs).ne')).sub_const
    (log 2)).sub ((h.div_const 2).mul_const (log π))
  exact (h1.add (hg.hasDerivAt.comp s (h.div_const 2))).add
    ((probeZeta_deriv hs).1.hasDerivAt.log (probeZeta_pos hs).ne')

theorem probeLogXi_bounds {T : ℝ} (ht : 3 ≤ T)
    (ht' : log 4 + log π + 2 * probeZeta 2 ≤ T) :
    0 < deriv probeLogXi (exp T + 1/2) ∧ deriv probeLogXi (exp T + 1/2) ≤ T := by
  let s := exp T + 1/2
  have hy : 4 ≤ exp T := by linarith [Real.add_one_le_exp T]
  have hs : 3 ≤ s := by unfold s; linarith
  have hp : 1 < s := by linarith
  have hx : 1 < s/2 := by linarith
  have hz := probeZeta_pos hp
  have hl : -probeZeta 2 ≤ deriv probeZeta s / probeZeta s := by
    rw [le_div_iff₀ hz]
    have h := mul_le_mul_of_nonneg_left (zeta_one hp)
      (probeZeta_pos (show (1 : ℝ) < 2 by norm_num)).le
    linarith only [h, zeta_lower hs]
  have hg : T - log 4 ≤ log (s/2 - 1) := by
    have h := log_le_log (by positivity : 0 < exp T / 4)
      (show exp T / 4 ≤ s/2 - 1 by unfold s; linarith)
    rwa [log_div (exp_pos _).ne' (by norm_num), log_exp] at h
  have hu : log (s/2) ≤ T := by
    rw [← Real.log_exp T]
    exact log_le_log (by linarith) (by unfold s; linarith)
  change 0 < deriv probeLogXi s ∧ deriv probeLogXi s ≤ T
  rw [(probeLogXi_derivative hp).deriv]
  have ha : 0 < 1 / s := by exact one_div_pos.mpr (by linarith)
  have hb := one_div_pos.mpr (sub_pos.mpr hp)
  constructor
  · linarith only [ht', ha, hb, hl, hg, gamma_lower hx]
  · have h1 : 1 / s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 1 / (s-1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h3 := div_nonpos_of_nonpos_of_nonneg (probeZeta_deriv hp).2 hz.le
    linarith only [ht, h1, h2, h3, hu, gamma_log_slope (show 0 < s/2 by linarith),
      log_nonneg (show 1 ≤ π by linarith [Real.pi_gt_three])]

theorem normalizedXi_derivative {s : ℝ} (hs : 1 < s) (b : ℝ) :
    HasDerivAt (normalizedXi b) (normalizedXi b s * deriv probeLogXi s) s := by
  have hd := (probeLogXi_derivative hs).differentiableAt.hasDerivAt
  apply (hd.exp.div_const b).congr_deriv
  unfold normalizedXi
  ring

theorem normalizedXi_ratio {T b : ℝ} (hb : 0 < b) (ht : 3 ≤ T)
    (ht' : log 4 + log π + 2 * probeZeta 2 ≤ T) :
    0 < deriv (normalizedXi b) (exp T + 1/2) ∧
    log (deriv (normalizedXi b) (exp T + 1/2)) -
      log (normalizedXi b (exp T + 1/2)) ≤ log T := by
  have hp : 1 < exp T + 1/2 := by linarith [Real.add_one_le_exp T]
  have h := probeLogXi_bounds ht ht'
  have h0 : 0 < normalizedXi b (exp T + 1/2) := div_pos (exp_pos _) hb
  rw [(normalizedXi_derivative hp b).deriv, log_mul h0.ne' h.1.ne']
  exact ⟨mul_pos h0 h.1, by linarith only [log_le_log h.1 h.2]⟩

theorem probeZeta_two_le : probeZeta 2 ≤ 2 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [zeta_sum h2]
  apply le_of_tendsto (zeta_summable h2).hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro n
  let F (k : ℕ) := -(2 / ((k : ℝ) + 1))
  calc
    _ ≤ ∑ k ∈ Finset.range n, (F (k+1) - F k) := by
      apply Finset.sum_le_sum
      intro k _
      unfold F
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_two]
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ 2 := by
      rw [Finset.sum_range_sub]
      have hk : F n ≤ 0 := neg_nonpos.mpr (by positivity)
      have hz : F 0 = -2 := by simp [F]
      linarith

theorem initial_threshold : log 4 + log π + 2 * probeZeta 2 ≤ 4 * π := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
    log_le_sub_one_of_pos Real.pi_pos, Real.pi_gt_three, probeZeta_two_le]


def xiBudget (b : ℝ) : ℝ :=
  initialConstant b + 1 + (0 + 4 * π)/2 + exp 2 / (2 * (4 * π))

/-- Uniform calibration at the real xi initial data. The canonical evolution
and the product comparison remain hypotheses. -/
theorem densityTest_of_xi {T b H : ℝ} {γ c d : ℝ → ℝ}
    (hb : 0 < b) (ht : 4 * π ≤ T)
    (flow : WeightedProbe (exp T) 0 T c d γ (taperedWeight (4 * π) T)
      (probeDensity (4 * π) T) (probeModel (4 * π)) (taperedRate (4 * π) T))
    (comparison : repeatedProduct H (exp T) ≤ c T)
    (hc : c 0 = normalizedXi b (exp T + 1/2))
    (hd : d 0 = deriv (normalizedXi b) (exp T + 1/2)) :
    DensityTest (4 * π) T (xiBudget b)
      H γ c d (taperedWeight (4 * π) T) (taperedRate (4 * π) T) := by
  have h3 : 3 ≤ T := by linarith [Real.pi_gt_three]
  unfold xiBudget
  apply densityTest_of_components (by linarith [Real.pi_gt_three]) ht le_rfl flow comparison
  · rw [hc]
    exact normalizedXi_upper (by linarith) hb
  · rw [hd, hc, add_zero]
    exact (normalizedXi_ratio hb h3 (initial_threshold.trans ht)).2

open MeasureTheory Zeta23 ActualZeroOrdinate

/-- A single repeated zero forces logarithmic mass, conditional on the
flow and finite comparison with the prescribed xi initial data. -/
theorem xi_collision_floor {K X b H : ℝ} {N : ℕ} {ρ : ℂ} {γ : ℝ → ℝ}
    (hb : 0 < b) (hK : 8 * π ≤ K) (hx : K + N ≤ X)
    (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (tests : ∀ i : ℕ, i < N → ∃ c d : ℝ → ℝ,
      WeightedProbe (exp (K+i)) 0 (K+i) c d γ (taperedWeight (4 * π) (K+i))
        (probeDensity (4 * π) (K+i)) (probeModel (4 * π)) (taperedRate (4 * π) (K+i)) ∧
      repeatedProduct H (exp (K+i)) ≤ c (K+i) ∧
      c 0 = normalizedXi b (exp (K+i) + 1/2) ∧
      d 0 = deriv (normalizedXi b) (exp (K+i) + 1/2))
    (hg : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 X), 0 < γ t)
    (hi : IntegrableOn (fun t => γ t * exp (-probeModel (4 * π) t - t)) (Set.Ioc 0 X))
    (hl : IntegrableOn (fun t => log (γ t * exp (-probeModel (4 * π) t - t)))
      (Set.Ioc 0 X)) :
    exp (-(4 * (max 0 (xiBudget b + log (ρ.im ^ 2)) + 1))) / 20 *
      (log (K+N) - log K) ≤
      ∫ t in Set.Ioc 0 X, γ t * exp (-probeModel (4 * π) t - t) := by
  refine collision_density_floor (a := 4 * π) (B := xiBudget b) (by positivity)
    (by linarith [Real.pi_gt_three]) (by linarith) hx hρ hm ?_ hg hi hl
  intro i h
  obtain ⟨c,d,hf,hp,hc,hd⟩ := tests i h
  have ht : 4 * π ≤ K + i := by linarith [Nat.cast_nonneg (α := ℝ) i, Real.pi_gt_three]
  exact ⟨c,d,_,_,densityTest_of_xi hb ht hf hp hc hd⟩

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.gamma_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gamma_envelope

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.gamma_log_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gamma_log_slope

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.probeZeta_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probeZeta_deriv

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.normalizedXi_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizedXi_formula

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.normalizedXi_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizedXi_upper

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.probeLogXi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probeLogXi_bounds

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.normalizedXi_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizedXi_derivative

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.normalizedXi_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizedXi_ratio

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.densityTest_of_xi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms densityTest_of_xi

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.probeZeta_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probeZeta_two_le

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.initial_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms initial_threshold

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.xi_collision_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xi_collision_floor

end RiemannResearch.Analysis.SuzukiTailMass
