/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPoles
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Local L¹ error on the approaching Mellin line

After subtraction of the double pole, each fixed nontrivial zero has a
vanishing normalized absolute integral on every sufficiently small interval.
No bound uniform over distinct roots is used here.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- The horizontal displacement is the reciprocal logarithm of X = 2^j. -/
def approach (j : ℕ) (t : ℝ) : ℂ :=
  1 / (((j : ℝ) * Real.log 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I

theorem approach_eq (j : ℕ) (t : ℝ) :
    approach j t = ((1 / ((j : ℝ) * Real.log 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
  rw [approach, Complex.ofReal_div, Complex.ofReal_one]

theorem approach_re (j : ℕ) (t : ℝ) :
    (approach j t).re = 1 / ((j : ℝ) * Real.log 2) := by
  rw [approach_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem approach_im (j : ℕ) (t : ℝ) : (approach j t).im = t := by
  rw [approach_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]

/-- A local analytic numerator suffices. Away from t = 0 the normalized
integrand tends to zero, with a constant majorant even near t = 0. -/
theorem simple_pole_integral {ρ : ℂ} {f g : ℂ → ℂ} (hg : AnalyticAt ℂ g ρ)
    (he : ∀ᶠ z in 𝓝[≠] ρ, (z - ρ) * f z = g z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      Tendsto (fun j : ℕ => (∫ t in Icc (-r) r, ‖f (ρ + approach j t)‖) /
        ((j : ℝ) * Real.log 2)) atTop (𝓝 0) := by
  let M := ‖g ρ‖ + 1
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) zero_le_one
  have hb : ∀ᶠ z in 𝓝 ρ, ‖g z‖ < M :=
    hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε, hε, hloc⟩ := Metric.eventually_nhds_iff.mp
    (hg.eventually_analyticAt.and (hb.and (eventually_nhdsWithin_iff.mp he)))
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro r hr hrε
  let a (j : ℕ) := 1 / ((j : ℝ) * Real.log 2)
  have ht : Tendsto (fun j : ℕ => (j : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, one_div] using! ht.inv_tendsto_atTop
  have hj : ∀ᶠ j : ℕ in atTop, 0 < a j ∧ a j < r :=
    (ht.eventually (eventually_gt_atTop 0)).mono (fun _ h => one_div_pos.mpr h) |>.and
      (ha.eventually (gt_mem_nhds hr))
  have hnorm (j : ℕ) (t : ℝ) : a j ≤ ‖approach j t‖ := by
    rw [show a j = (approach j t).re from (approach_re j t).symm]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hnear (j : ℕ) (hj' : 0 < a j ∧ a j < r) (t : ℝ) (ht' : t ∈ Icc (-r) r) :
      AnalyticAt ℂ g (ρ + approach j t) ∧ ‖g (ρ + approach j t)‖ < M ∧
        approach j t * f (ρ + approach j t) = g (ρ + approach j t) := by
    have hd : dist (ρ + approach j t) ρ < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, approach_eq]
      apply (norm_add_le _ _).trans_lt
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hj'.1]
      change a j + |t| < ε
      linarith only [hrε, hj'.2, abs_le.mpr ht']
    obtain ⟨hz, hm, hf⟩ := hloc hd
    have hn : ρ + approach j t ≠ ρ := by
      exact add_ne_left.mpr (norm_pos_iff.mp (hj'.1.trans_le (hnorm j t)))
    exact ⟨hz, hm, by simpa only [add_sub_cancel_left] using hf hn⟩
  let F (j : ℕ) (t : ℝ) := ‖g (ρ + approach j t)‖ * (a j / ‖approach j t‖)
  have hlim : Tendsto (fun j => ∫ t in Icc (-r) r, F j t) atTop
      (𝓝 (∫ _t in Icc (-r) r, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · filter_upwards [hj] with j h
      have hc : ContinuousOn (F j) (Icc (-r) r) := by
        intro t ht'
        have hp : Continuous (approach j) := by unfold approach; fun_prop
        have hz : ContinuousAt (fun u => g (ρ + approach j u)) t :=
          (hnear j h t ht').1.continuousAt.comp (f := fun u => ρ + approach j u)
            (continuous_const.add hp).continuousAt
        exact (hz.norm.mul (continuousAt_const.div hp.continuousAt.norm
          (h.1.trans_le (hnorm j t)).ne')).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Icc
    · filter_upwards [hj] with j h
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
      have hp := h.1.trans_le (hnorm j t)
      have hn := div_nonneg h.1.le hp.le
      rw [Real.norm_of_nonneg (show 0 ≤ F j t from mul_nonneg (norm_nonneg _) hn)]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hp).mpr (hnorm j t))).trans
        (hnear j h t ht').2.1.le
    · exact (continuous_const : Continuous (fun _ : ℝ => M)).continuousOn.integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae
        (volume.ae_ne (0 : ℝ))] with t ht' ht0
      have hu : Tendsto (fun j => M * (a j / |t|)) atTop (𝓝 0) := by
        simpa only [zero_div, mul_zero] using (ha.div_const |t|).const_mul M
      apply squeeze_zero' _ _ hu
      · filter_upwards [hj] with j h
        exact mul_nonneg (norm_nonneg _) (div_nonneg h.1.le (norm_nonneg _))
      · filter_upwards [hj] with j h
        have hi : |t| ≤ ‖approach j t‖ := by
          simpa only [approach_im] using Complex.abs_im_le_norm (approach j t)
        exact mul_le_mul (hnear j h t ht').2.1.le
          (div_le_div_of_nonneg_left h.1.le (abs_pos.mpr ht0) hi)
          (div_nonneg h.1.le (norm_nonneg _)) hM
  rw [integral_zero] at hlim
  apply hlim.congr'
  filter_upwards [hj] with j h
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
  have heq := (hnear j h t ht').2.2
  have hp := (h.1.trans_le (hnorm j t)).ne'
  unfold F
  rw [← heq, norm_mul, mul_assoc, mul_left_comm ‖approach j t‖,
    mul_div_cancel₀ _ hp]
  simp only [a, div_eq_mul_inv, one_mul]

/-- The full weighted quotient, after subtracting the explicit double pole,
has vanishing normalized absolute integral on a fixed local interval. -/
theorem weighted_second_local {ρ : ℂ} (hz : IsNontrivialZero ρ)
    {w : ℂ → ℂ} (hw : AnalyticAt ℂ w ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      Tendsto (fun j : ℕ => (∫ t in Icc (-r) r,
        ‖deriv (deriv riemannZeta) (ρ + approach j t) / riemannZeta (ρ + approach j t) *
          w (ρ + approach j t) -
          (zeroMult ρ : ℂ) * ((zeroMult ρ : ℂ) - 1) * w ρ / (approach j t) ^ 2‖) /
        ((j : ℝ) * Real.log 2)) atTop (𝓝 0) := by
  obtain ⟨b, v, hv, he⟩ := weighted_second_at_zero hz hw
  let f (s : ℂ) := deriv (deriv riemannZeta) s / riemannZeta s * w s -
    (zeroMult ρ : ℂ) * ((zeroMult ρ : ℂ) - 1) * w ρ / (s - ρ) ^ 2
  let g (s : ℂ) := b + (s - ρ) * v s
  have hg : AnalyticAt ℂ g ρ :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hv)
  have hh : ∀ᶠ s in 𝓝[≠] ρ, (s - ρ) * f s = g s := by
    filter_upwards [self_mem_nhdsWithin, he] with s hs h
    dsimp only [f, g]
    rw [h, add_assoc, add_sub_cancel_left, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)]
  simpa only [f, add_sub_cancel_left] using simple_pole_integral hg hh

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.weighted_second_local' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_second_local

end RiemannResearch.Analysis.QuadraticSelbergWindow
