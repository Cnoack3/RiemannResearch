import RiemannResearch.Analysis.MellinBandDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exponential convolution estimates for the average over frequency -/
noncomputable section
open Filter Set MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology ArithmeticFunction
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight

open Real

theorem band_hat_bound {h : ℝ → ℝ} {A b : ℝ} (ha : 1 ≤ A)
    (hh : ∀ u ∈ Icc (0:ℝ) 1, |h u - 1| ≤ A*u) (hb : b ∈ Icc (0:ℝ) 1) :
    |h b| ≤ A+1 := by
  have h1 := abs_le.mp (hh b hb)
  have h2 := mul_le_of_le_one_right (by linarith : 0 ≤ A) hb.2
  rw [abs_le]
  constructor <;> linarith

private theorem left_integral (x y : ℝ) {L : ℝ} (hp : 0 < L) (hy : 0 ≤ y)
    (hy' : y = 0 ∨ y*L ≤ x) :
    (∫ b in (0:ℝ)..y, exp (-|x-b*L|)) ≤ 1/L := by
  rcases hy' with rfl|hy'
  · simp; positivity
  have hd (b : ℝ) : HasDerivAt (fun u => exp (u*L-x)/L) (exp (b*L-x)) b := by
    have hder := ((((hasDerivAt_id' b).mul_const L).sub_const x).exp.div_const L)
    exact hder.congr_deriv (by
      try simp only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      field_simp <;> ring)
  refine (intervalIntegral.integral_mono_on hy
    ((show Continuous (fun b => exp (-|x-b*L|)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun b => exp (b*L-x)) by fun_prop).intervalIntegrable _ _)
    (fun b _ => exp_le_exp.mpr (by linarith [le_abs_self (x-b*L)]))).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
    ((show Continuous (fun b => exp (b*L-x)) by fun_prop).intervalIntegrable _ _)]
  exact (sub_le_self _ (by positivity)).trans
    (div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith)) hp.le)

private theorem right_integral (x y : ℝ) {L : ℝ} (hp : 0 < L) (hy : y ≤ 1)
    (hy' : y = 1 ∨ x ≤ y*L) :
    (∫ b in y..1, exp (-|x-b*L|)) ≤ 1/L := by
  rcases hy' with rfl|hy'
  · simp; positivity
  have hd (b : ℝ) : HasDerivAt (fun u => -exp (x-u*L)/L) (exp (x-b*L)) b := by
    have hder := ((((hasDerivAt_id' b).mul_const L).const_sub x).exp.neg.div_const L)
    exact hder.congr_deriv (by
      try simp only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      field_simp <;> ring)
  refine (intervalIntegral.integral_mono_on hy
    ((show Continuous (fun b => exp (-|x-b*L|)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun b => exp (x-b*L)) by fun_prop).intervalIntegrable _ _)
    (fun b _ => exp_le_exp.mpr (by linarith [neg_le_abs (x-b*L)]))).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
    ((show Continuous (fun b => exp (x-b*L)) by fun_prop).intervalIntegrable _ _),
    neg_div, neg_div, neg_sub_neg]
  exact (sub_le_self _ (by positivity)).trans
    (div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith)) hp.le)

theorem laplace_integral (x : ℝ) {L : ℝ} (hp : 0 < L) :
    (∫ b in (0:ℝ)..1, exp (-|x-b*L|)) ≤ 2/L := by
  let y := min 1 (max 0 (x/L))
  have hy : 0 ≤ y := le_min zero_le_one (le_max_left _ _)
  have hy' : y ≤ 1 := min_le_left _ _
  have hl : y = 0 ∨ y*L ≤ x := by
    rcases le_total (x/L) 0 with h|h
    · left; simp [y, max_eq_left h]
    · right; rw [← le_div_iff₀ hp]; exact (min_le_right _ _).trans (max_eq_right h).le
  have hr : y = 1 ∨ x ≤ y*L := by
    rcases le_total 1 (max 0 (x/L)) with h|h
    · left; exact min_eq_left h
    · right; rw [← div_le_iff₀ hp]; exact (le_max_right _ _).trans (min_eq_right h).ge
  have hc : Continuous (fun b => exp (-|x-b*L|)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 y)
    (hc.intervalIntegrable y 1)]
  exact (add_le_add (left_integral x y hp hy hl) (right_integral x y hp hy' hr)).trans_eq
    (by ring)

def frequencyWeight (h : ℝ → ℝ) (L : ℝ) (m : ℕ) :=
  ∫ b in (0:ℝ)..1, h b * ray (b*L) (log m)

theorem coefficient_bound {h : ℝ → ℝ} {A L : ℝ} (hp : 0 < L)
    (hc : Continuous h) (ha : 1 ≤ A) (hh : ∀ u ∈ Icc (0:ℝ) 1, |h u - 1| ≤ A*u)
    (m : ℕ) : |frequencyWeight h L m| ≤ (A+1)*4/L := by
  let x := log (m:ℝ)
  have hf (z : ℝ) : Continuous (fun b => exp (-|z-b*L|)) := by fun_prop
  have hg : Continuous (fun b => h b * ray (b*L) x) := by unfold ray; fun_prop
  unfold frequencyWeight
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  have hsum : Continuous (fun b => exp (-|x-b*L|) + exp (-|-x-b*L|)) :=
    (hf x).add (hf (-x))
  apply (intervalIntegral.integral_mono_on zero_le_one (hg.norm.intervalIntegrable _ _)
    ((hsum.const_mul (A+1)).intervalIntegrable _ _)
    (fun b hb => ?_)).trans
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hf x).intervalIntegrable _ _) ((hf (-x)).intervalIntegrable _ _)]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (laplace_integral x hp) (laplace_integral (-x) hp))
      (by linarith : 0 ≤ A+1)).trans_eq ?_
    ring
  · change ‖h b * ray (b*L) x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, ray, abs_of_nonneg (by positivity :
      0 ≤ exp (-|x-b*L|) + exp (-|x+b*L|)), show -x-b*L = -(x+b*L) by ring, abs_neg]
    exact mul_le_mul_of_nonneg_right (band_hat_bound ha hh hb) (by positivity)

def frequencyMain (h : ℝ → ℝ) (L : ℝ) := ∫ b in (0:ℝ)..1, h b * exp (-(b*L))

theorem main_bound {h : ℝ → ℝ} {A L : ℝ} (hp : 0 < L)
    (hc : Continuous h) (ha : 1 ≤ A) (hh : ∀ u ∈ Icc (0:ℝ) 1, |h u - 1| ≤ A*u) :
    |frequencyMain h L - 1/L| ≤ (A+1)/L^2 := by
  let f := fun b => exp (-(b*L))
  have hf : Continuous f := by unfold f; fun_prop
  have hd (b : ℝ) : HasDerivAt (fun u => -f u/L) (f b) b := by
    unfold f
    have hder := (((hasDerivAt_id' b).mul_const L).neg.exp.neg.div_const L)
    exact hder.congr_deriv (by
      try simp only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      field_simp <;> ring)
  have hx (b : ℝ) : HasDerivAt (fun u => -(1+u*L)*f u/L^2) (b*f b) b := by
    unfold f
    have hh := (hasDerivAt_id' b).mul_const L
    have hder := ((((hh.const_add 1).neg).mul hh.neg.exp).div_const (L^2))
    exact hder.congr_deriv (by
      try simp only [Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
      field_simp <;> ring)
  have hg : Continuous (fun b => b*f b) := continuous_id.mul hf
  have hi : (∫ b in (0:ℝ)..1, b*f b) ≤ 1/L^2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hx b)
      (hg.intervalIntegrable _ _)]
    simp only [f, zero_mul, add_zero, neg_zero, exp_zero, mul_one, neg_div, sub_neg_eq_add]
    have : -(1 + 1 * L) * exp (-(1*L)) / L^2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) (exp_pos _).le) (sq_nonneg _)
    linarith
  have hi' : |(∫ b in (0:ℝ)..1, f b) - 1/L| ≤ 1/L^2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
      (hf.intervalIntegrable _ _)]
    simp only [f, zero_mul, neg_zero, exp_zero, one_mul]
    rw [show -exp (-L) / L - -1/L - 1/L = -(exp (-L)/L) by ring,
      abs_neg, abs_of_pos (by positivity : 0 < exp (-L)/L), exp_neg]
    have he : L ≤ exp L := by linarith [add_one_le_exp L]
    field_simp
    <;> linarith
  have he : |frequencyMain h L - (∫ b in (0:ℝ)..1, f b)| ≤ A * (1/L^2) := by
    have hfg : IntervalIntegrable (fun b => h b * f b) volume 0 1 :=
      (hc.mul hf).intervalIntegrable _ _
    change |(∫ b in (0:ℝ)..1, h b * f b) - (∫ b in (0:ℝ)..1, f b)| ≤ _
    rw [← intervalIntegral.integral_sub hfg (hf.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one
        (((hc.mul hf).sub hf).norm.intervalIntegrable _ _)
        ((hg.const_mul A).intervalIntegrable _ _) ?_).trans ?_)
    · intro b hb
      change ‖h b * f b - f b‖ ≤ A * (b*f b)
      rw [Real.norm_eq_abs, ← sub_one_mul, abs_mul, abs_of_pos (show 0 < f b from exp_pos _),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hh b hb) (exp_pos _).le
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hi (by linarith)
  rw [show (A+1)/L^2 = A*(1/L^2)+1/L^2 by ring]
  rw [abs_le] at he hi' ⊢
  constructor <;> linarith

end RiemannResearch.Analysis.UnitProbe.MellinSampling
