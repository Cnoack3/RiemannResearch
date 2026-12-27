/-
Copyright (c) 2026 Christian Noack. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Noack
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomially weighted waves for the Mertens energy projection

The frequency is the difference of two ordinates times the logarithmic cutoff.
The degree is the sum of the individual test degrees. The bound is uniform in
that degree. This is the integration by parts step of the all-orders extension
of the finite Fourier argument in the note on Mertens sparse energy.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.RH.MertensWeightedEnergy

/-- The Fourier integral giving a polynomial Gram entry on the unit interval. -/
def waveMoment (n : ℕ) (t : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (x : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I * x)

private theorem waveExp_norm (t x : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I * x)‖ = 1 := by
  simp [Complex.norm_exp]

/-- The exact zero-frequency entry, valid also for constant waves. -/
theorem waveMoment_zero (n : ℕ) : waveMoment n 0 = 1 / ((n : ℂ) + 1) := by
  simp only [waveMoment, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    ← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal, integral_pow]
  simp

private theorem waveMoment_trivial (n : ℕ) (t : ℝ) :
    ‖waveMoment n t‖ ≤ 1 / ((n : ℝ) + 1) := by
  unfold waveMoment
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
  have he : (∫ x in (0 : ℝ)..1, ‖(x : ℂ) ^ n * Complex.exp ((t : ℂ) * Complex.I * x)‖) =
      ∫ x in (0 : ℝ)..1, x ^ n := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp only
    rw [norm_mul, norm_pow, waveExp_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.1]
  rw [he, integral_pow]
  simp

private theorem waveMoment_parts (n : ℕ) (t : ℝ) :
    (n : ℂ) * waveMoment (n - 1) t + ((t : ℂ) * Complex.I) * waveMoment n t =
      Complex.exp ((t : ℂ) * Complex.I) - (0 : ℂ)^n := by
  let c := (t : ℂ) * Complex.I
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ) ^ n * Complex.exp (c * y))
      ((n : ℂ) * ((x : ℂ) ^ (n - 1) * Complex.exp (c * x)) +
       c * ((x : ℂ) ^ n * Complex.exp (c * x))) x := by
    have hx := (hasDerivAt_id' x).ofReal_comp
    rw [Complex.ofReal_one] at hx
    have hprod := (hx.fun_pow n).mul (hx.const_mul c).cexp
    rw [show (n : ℂ) * ((x : ℂ) ^ (n - 1) * Complex.exp (c * x)) +
        c * ((x : ℂ) ^ n * Complex.exp (c * x)) =
        ((n : ℂ) * (x : ℂ) ^ (n - 1) * 1) * Complex.exp (c * x) +
        (x : ℂ) ^ n * (Complex.exp (c * x) * (c * 1)) by ring]
    exact hprod
  have ha : IntervalIntegrable
      (fun x : ℝ => (n : ℂ) * ((x : ℂ) ^ (n - 1) * Complex.exp (c * x))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hb : IntervalIntegrable
      (fun x : ℝ => c * ((x : ℂ) ^ n * Complex.exp (c * x))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  simpa [waveMoment, c] using he

/-- A degree-independent Fourier bound for distinct frequencies. -/
theorem waveMoment_bound (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ‖waveMoment n t‖ ≤ 2 / |t| := by
  rw [le_div_iff₀ (abs_pos.mpr ht), mul_comm]
  have hc : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
  rw [← hc, ← norm_mul]
  have he := waveMoment_parts n t
  have ht' : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero] at he
    rw [he]
    exact (norm_sub_le _ _).trans (by rw [ht', norm_one]; norm_num)
  | succ n =>
    simp only [Nat.succ_sub_one, zero_pow (Nat.succ_ne_zero n), sub_zero] at he
    rw [eq_sub_of_add_eq' he]
    refine (norm_sub_le _ _).trans ?_
    rw [ht', norm_mul, Complex.norm_natCast, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_left (waveMoment_trivial n t)
      (by positivity : 0 ≤ (n : ℝ) + 1)
    rw [mul_one_div, div_self (by positivity)] at h
    linarith

/-- Fixed distinct ordinates become orthogonal as the log cutoff grows. -/
theorem waveMoment_tendsto (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun Y : ℝ => waveMoment n (a * Y)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_id.const_mul_atTop (abs_pos.mpr ha)))
    (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
  simpa [abs_mul, abs_of_pos hY] using waveMoment_bound n (mul_ne_zero ha hY.ne')

end RiemannResearch.RH.MertensWeightedEnergy
