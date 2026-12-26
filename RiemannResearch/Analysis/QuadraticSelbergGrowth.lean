/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RHInteriorLogDerivative
import RiemannResearch.RH.RiemannHypothesisRightHalfStrip
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.XiLogDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The second zeta quotient on interior right strips

The radius of the Cauchy circle is half the distance of the strip
to the critical line. The resulting constant is allowed to depend
on the left edge. This estimate controls a contour shift for a fixed
left edge, and does not assert uniformity as the edge approaches 1/2.
-/

noncomputable section
open Metric
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

theorem strip_nonzero (rh : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  rcases lt_or_ge s.re 1 with hr | hr
  · exact RiemannResearch.RH.riemannHypothesis_iff_right_half_strip_zero_free.mp rh s hs hr
  · exact riemannZeta_ne_zero_of_one_le_re hr

theorem quotient_identity {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    deriv (deriv riemannZeta) s / riemannZeta s =
      deriv (logDeriv riemannZeta) s + (logDeriv riemannZeta s) ^ 2 := by
  have h := Zeta23.WeilEF.analyticAt_riemannZeta hs
  have hd := h.deriv.differentiableAt.hasDerivAt.div h.differentiableAt.hasDerivAt hz
  unfold logDeriv
  rw [hd.deriv, Pi.div_apply]
  field_simp
  ring

private theorem disk_data (rh : RiemannHypothesis) {t δ : ℝ} (ht : 3 ≤ |t|) (hδ : 0 < δ)
    {z : ℂ} (hz : dist z (3 / 2 + Complex.I * (t : ℂ)) ≤ 1 - δ) :
    z ≠ 1 ∧ riemannZeta z ≠ 0 ∧ AnalyticAt ℂ (logDeriv riemannZeta) z := by
  rw [dist_eq_norm] at hz
  have hs : z ≠ 1 := by
    intro he
    subst z
    have h := (Complex.abs_im_le_norm _).trans hz
    have hi : ((1 : ℂ) - (3 / 2 + Complex.I * (t : ℂ))).im = -t := by simp
    rw [hi, abs_neg] at h
    linarith only [h, hδ, ht]
  have hr : 1 / 2 < z.re := by
    have h := (Complex.abs_re_le_norm _).trans hz
    have he : (z - (3 / 2 + Complex.I * (t : ℂ))).re = z.re - 3 / 2 := by simp
    rw [he, abs_le] at h
    linarith only [h.1, hδ]
  have hn := strip_nonzero rh hr
  have ha := Zeta23.WeilEF.analyticAt_riemannZeta hs
  exact ⟨hs, hn, ha.deriv.div ha hn⟩

/-- Under RH, on each fixed strip from a strictly interior abscissa to two,
the quotient of the second derivative by zeta grows at most quadratically
in log height. -/
theorem quotient_bound (rh : RiemannHypothesis) {a : ℝ} (ha : 1 / 2 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, a ≤ σ → σ ≤ 2 → 3 ≤ |t| →
      ‖deriv (deriv riemannZeta) ((σ : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (Real.log |t|) ^ 2 := by
  let δ := (a - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, hC, hbound⟩ := RHInteriorLogDerivative.logDeriv_zeta_disk_of_riemannHypothesis rh
    (show 0 < 1 - δ by dsimp [δ]; linarith) (show 1 - δ < 1 by linarith)
  refine ⟨C / δ + C ^ 2, by positivity, ?_⟩
  intro σ t hl hu ht
  let p : ℂ := 3 / 2 + Complex.I * (t : ℂ)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs : dist s p ≤ 1 - 2 * δ := by
    rw [dist_eq_norm, show s - p = ((σ - 3 / 2 : ℝ) : ℂ) by dsimp [s, p]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp [δ]
    constructor <;> linarith
  have hi {z : ℂ} (hz : dist z s ≤ δ) : dist z p ≤ 1 - δ :=
    (dist_triangle z s p).trans (by linarith only [hs, hz])
  have hb {z : ℂ} (hz : dist z p ≤ 1 - δ) :
      ‖logDeriv riemannZeta z‖ ≤ C * Real.log |t| := by
    rw [dist_eq_norm] at hz
    have h := hbound t (by linarith) (z - p) hz
    rw [show z - p + 3 / 2 + Complex.I * (t : ℂ) = z by dsimp [p]; ring] at h
    exact h
  have hd : ‖deriv (logDeriv riemannZeta) s‖ ≤ C * Real.log |t| / δ := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    · constructor
      · intro z hz
        have h := disk_data rh ht hδ (hi (mem_ball.mp hz).le)
        exact h.2.2.differentiableAt.differentiableWithinAt
      · intro z hz
        have he := closure_ball_subset_closedBall hz
        exact (disk_data rh ht hδ (hi (mem_closedBall.mp he))).2.2.continuousAt.continuousWithinAt
    · exact fun z hz => hb (hi (mem_sphere.mp hz).le)
  have hr : dist s p ≤ 1 - δ := by linarith
  have hz := disk_data rh ht hδ hr
  have hlog : 1 ≤ Real.log |t| := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    linarith [Real.exp_one_lt_d9]
  rw [quotient_identity hz.1 hz.2.1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow]
  apply (add_le_add hd (pow_le_pow_left₀ (norm_nonneg _) (hb hr) 2)).trans
  have hle : Real.log |t| ≤ Real.log |t| ^ 2 := by nlinarith
  calc
    C * Real.log |t| / δ + (C * Real.log |t|) ^ 2 ≤
        C * Real.log |t| ^ 2 / δ + (C * Real.log |t|) ^ 2 :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hC.le) hδ.le) le_rfl
    _ = _ := by ring

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.quotient_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quotient_bound

end RiemannResearch.Analysis.QuadraticSelbergWindow
