/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergDisk
import RiemannResearch.Analysis.QuadraticSelbergGrowth
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.XiLogDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A local Poisson majorant for the second zeta quotient

A Cauchy estimate on the remainder after removing the poles costs only
one inverse power of the distance to the line. Weighted Cauchy–Schwarz on
the finite sum of poles leaves the Poisson kernels available for integration.
-/

noncomputable section
open Metric
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private def localPoles (S : Finset ℂ) (m : ℂ → ℝ) (z : ℂ) :=
  ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)

private def localSquares (S : Finset ℂ) (m : ℂ → ℝ) (z : ℂ) :=
  ∑ ρ ∈ S, m ρ / ‖z - ρ‖ ^ 2

private theorem localPoles_deriv {S : Finset ℂ} (m : ℂ → ℝ)
    (hr : ∀ ρ ∈ S, ρ.re = 1 / 2) {s : ℂ} (hs : 1 / 2 < s.re) :
    HasDerivAt (localPoles S m) (∑ ρ ∈ S, -(m ρ : ℂ) / (s - ρ) ^ 2) s := by
  unfold localPoles
  apply HasDerivAt.fun_sum
  intro ρ hρ
  have hn : s - ρ ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [he, hr ρ hρ] at hs
    exact lt_irrefl _ hs)
  simpa only [zero_mul, mul_one, zero_sub] using!
    (hasDerivAt_const s (m ρ : ℂ)).div ((hasDerivAt_id s).sub_const ρ) hn

private theorem localPoles_bounds {S : Finset ℂ} {m : ℂ → ℝ}
    (hm : ∀ ρ ∈ S, 0 ≤ m ρ) (hr : ∀ ρ ∈ S, ρ.re = 1 / 2)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖deriv (localPoles S m) s‖ ≤ localSquares S m s ∧
      ‖localPoles S m s‖ ^ 2 ≤ (∑ ρ ∈ S, m ρ) * localSquares S m s := by
  unfold localSquares
  constructor
  · rw [(localPoles_deriv m hr hs).deriv]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ρ hρ => ?_)
    rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm ρ hρ)]
  · unfold localPoles
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hm
      (fun ρ hρ => div_nonneg (hm ρ hρ) (sq_nonneg _))
    intro ρ hρ
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm ρ hρ), div_pow,
      ← mul_div_assoc, sq]

private theorem local_geometry {a t k : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (ht : |t - k| ≤ 1 / 2) {s : ℂ} (hs : s.re = 1 / 2 + a) (hi : s.im = t)
    {z : ℂ} (hz : dist z s ≤ a / 100) :
    1 / 2 < z.re ∧ ‖z - (3 / 2 + (k : ℂ) * Complex.I)‖ ≤ 23 / 20 := by
  let p := 3 / 2 + (k : ℂ) * Complex.I
  have hd : dist s p ≤ 9 / 8 := by
    have hp : p.re = 3 / 2 := by simp [p]
    have hq : p.im = k := by simp [p]
    have hc : (t - k) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    have he : dist s p ^ 2 ≤ 5 / 4 := by
      rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, hs, hi, hp, hq]
      nlinarith only [hc, mul_nonneg ha.le (show 0 ≤ 2 - a by linarith)]
    nlinarith only [he]
  have hzr := (Complex.abs_re_le_norm (z - s)).trans (by rwa [← dist_eq_norm] : ‖z - s‖ ≤ a / 100)
  rw [Complex.sub_re, hs, abs_le] at hzr
  refine ⟨by linarith only [hzr.1, ha], ?_⟩
  change ‖z - p‖ ≤ _
  rw [← dist_eq_norm]
  exact (dist_triangle z s p).trans (by linarith only [hz, hd, ha'])

private theorem local_deriv_bound (rh : RiemannHypothesis)
    {a t k B : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) (ht : |t - k| ≤ 1 / 2)
    (hk : 5 ≤ |k|) {s : ℂ} (hs : s.re = 1 / 2 + a) (hi : s.im = t)
    {S : Finset ℂ} {m : ℂ → ℝ} (hr : ∀ ρ ∈ S, ρ.re = 1 / 2)
    (hb : ∀ z : ℂ, 1 / 2 < z.re → ‖z - (3 / 2 + (k : ℂ) * Complex.I)‖ ≤ 23 / 20 →
      ‖logDeriv riemannZeta z - localPoles S m z‖ ≤ B) :
    ‖deriv (logDeriv riemannZeta - localPoles S m) s‖ ≤ B / (a / 100) := by
  have hdiff (z : ℂ) (hz : dist z s ≤ a / 100) :
      DifferentiableAt ℂ (logDeriv riemannZeta - localPoles S m) z := by
    have hl := (local_geometry ha ha' ht hs hi hz).1
    have hne : z ≠ 1 := by
      intro he
      have hu := (local_geometry ha ha' ht hs hi hz).2
      rw [he] at hu
      have hd := (Complex.abs_im_le_norm _).trans hu
      simp at hd
      linarith only [hk, hd]
    have hf := Zeta23.WeilEF.analyticAt_riemannZeta hne
    have hv : AnalyticAt ℂ (logDeriv riemannZeta) z := hf.deriv.div hf (strip_nonzero rh hl)
    exact hv.differentiableAt.sub (localPoles_deriv m hr hl).differentiableAt
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < a / 100)
  · constructor
    · intro z hz
      exact (hdiff z (mem_ball.mp hz).le).differentiableWithinAt
    · intro z hz
      have hcont := hdiff z (mem_closedBall.mp (closure_ball_subset_closedBall hz))
      exact hcont.continuousAt.continuousWithinAt
  · intro z hz
    have hu := local_geometry ha ha' ht hs hi (mem_sphere.mp hz).le
    exact hb z hu.1 hu.2

private theorem absorb_local_terms {a B D P : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (hb : 1 ≤ B) (hd : 0 ≤ D) (hp : P ^ 2 ≤ B * D) :
    a * (B / (a / 100) + D + (B + P) ^ 2) ≤ (12 * B) ^ 2 + 12 * B * (a * D) := by
  have hh : (B + P) ^ 2 ≤ 2 * B ^ 2 + 2 * B * D := by nlinarith [sq_nonneg (B - P)]
  have hb' := mul_le_mul_of_nonneg_right hb (zero_le_one.trans hb)
  have hc := mul_le_mul_of_nonneg_right hb (mul_nonneg ha.le hd)
  have hl := mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) (sq_nonneg B)
  calc
    _ = 100 * B + a * D + a * (B + P) ^ 2 := by field_simp
    _ ≤ 100 * B + a * D + a * (2 * B ^ 2 + 2 * B * D) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hh ha.le)
    _ ≤ _ := by nlinarith only [hb', hc, hl, sq_nonneg B, mul_nonneg ha.le hd]

/-- A local majorant with a finite positive combination of Poisson kernels.
The same S and masses work for every abscissa and height in the window. -/
theorem local_majorant (rh : RiemannHypothesis) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℝ, 5 ≤ |k| →
      ∃ (S : Finset ℂ) (m : ℂ → ℝ), (∀ ρ ∈ S, 0 ≤ m ρ) ∧
        (∑ ρ ∈ S, m ρ) ≤ C * Real.log (|k| + 3) ∧
        ∀ a t : ℝ, 0 < a → a < 1 / 2 → |t - k| ≤ 1 / 2 →
          let s : ℂ := ((1 / 2 + a : ℝ) : ℂ) + t * Complex.I
          a * ‖deriv (deriv riemannZeta) s / riemannZeta s‖ ≤
            (C * Real.log (|k| + 3)) ^ 2 + (C * Real.log (|k| + 3)) *
              ∑ ρ ∈ S, m ρ * (a / (a ^ 2 + (t - ρ.im) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := disk_expansion rh
  refine ⟨12 * C, by linarith, ?_⟩
  intro k hk
  obtain ⟨S, m, hm, hr, ht, hb⟩ := h k hk
  let B := C * Real.log (|k| + 3)
  have hlog : 1 ≤ Real.log (|k| + 3) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC hlog
  have hb' : ∀ z : ℂ, 1 / 2 < z.re → ‖z - (3 / 2 + (k : ℂ) * Complex.I)‖ ≤ 23 / 20 →
      ‖logDeriv riemannZeta z - localPoles S m z‖ ≤ B := hb
  rw [mul_assoc]
  refine ⟨S, m, hm, ht.trans (by change B ≤ 12 * B; linarith), ?_⟩
  intro a t ha ha' htk s
  have hs : s.re = 1 / 2 + a := by simp [s]
  have hi : s.im = t := by simp [s]
  have hs' : 1 / 2 < s.re := by linarith
  have hne : s ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at hs
    linarith
  have hx := strip_nonzero rh hs'
  have hf := Zeta23.WeilEF.analyticAt_riemannZeta hne
  have hz : AnalyticAt ℂ (logDeriv riemannZeta) s := hf.deriv.div hf hx
  let D := localSquares S m s
  have hd : 0 ≤ D := Finset.sum_nonneg fun ρ hρ => div_nonneg (hm ρ hρ) (sq_nonneg _)
  have he : a * D = ∑ ρ ∈ S, m ρ * (a / (a ^ 2 + (t - ρ.im) ^ 2)) := by
    dsimp only [D, localSquares]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hs, hi,
      hr ρ hρ, add_sub_cancel_left, ← sq, ← sq]
    ring
  rw [← he, quotient_identity hne hx]
  obtain ⟨hp, hp'⟩ := localPoles_bounds hm hr hs'
  have hdz := local_deriv_bound rh ha ha' htk hk hs hi hr hb'
  rw [deriv_sub hz.differentiableAt (localPoles_deriv m hr hs').differentiableAt] at hdz
  have h₁ : ‖deriv (logDeriv riemannZeta) s‖ ≤ B / (a / 100) + D :=
    (norm_le_norm_sub_add (deriv (logDeriv riemannZeta) s)
      (deriv (localPoles S m) s)).trans (add_le_add hdz hp)
  have hu := local_geometry ha ha' htk hs hi (show dist s s ≤ a / 100 by rw [dist_self]; positivity)
  have h₂ := (norm_le_norm_sub_add (logDeriv riemannZeta s) (localPoles S m s)).trans
    (add_le_add (hb' s hs' hu.2) le_rfl)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ha.le).trans ?_
  rw [norm_pow]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)) ha.le).trans
      (absorb_local_terms ha ha' hB hd (hp'.trans (mul_le_mul_of_nonneg_right ht hd)))

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.local_majorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms local_majorant

end RiemannResearch.Analysis.QuadraticSelbergWindow
