/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergEdgeLaw
import RiemannResearch.Analysis.QuadraticSelbergMass
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.QuadraticSelbergPairSeries
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Energy and the sine response at the prime two

We retain the exact difference between log(2) times the second moment
and the first prime sample. Under RH the charge is below one half and the sine
argument has square at most 1/8. The cubic and quintic bounds then
give a positive quadratic correction in the energy and a relative
upper bound on the difference. The derivative proof of the quintic
bound follows the internal `FMZArcMargin` argument.
-/

noncomputable section
open Real MeasureTheory
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private theorem cos_four {x : ℝ} (hx : 0 < x) :
    cos x < 1 - x^2/2 + x^4/24 := by
  let f (t : ℝ) := 1 - t^2/2 + t^4/24 - cos t
  have hd (t : ℝ) : deriv f t = sin t - (t - t^3/6) := by
    simp (disch := fun_prop) [f]
    ring
  have hm : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    rw [interior_Ici]
    intro t ht
    rw [hd]
    exact sub_pos.mpr (sin_gt_sub_cube ht)
  have he := hm (show (0:ℝ) ∈ Set.Ici 0 by simp) hx.le hx
  simpa [f] using he

private theorem sin_le_sub_cube_add_pow_five {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x^3/6 + x^5/120 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp
  let f (t : ℝ) := t - t^3/6 + t^5/120 - sin t
  have hd (t : ℝ) : deriv f t = 1 - t^2/2 + t^4/24 - cos t := by
    simp (disch := fun_prop) [f]
    ring
  have hm : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop)
    rw [interior_Ici]
    intro t ht
    rw [hd]
    exact sub_pos.mpr (cos_four ht)
  have he := hm (show (0:ℝ) ∈ Set.Ici 0 by simp) hx h
  simpa [f] using he.le

/-- Two-sided polynomial comparison before taking the empirical mean. -/
private theorem scalar_gap_positive {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / 2) :
    53 / 320 * log 2 ^ 3 * x ^ 4 ≤ log 2 * x ^ 2 - x * sin (x * log 2) ∧
    log 2 * x ^ 2 - x * sin (x * log 2) ≤ 1 / 48 * log 2 * x ^ 2 := by
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  have ht : 0 ≤ x * log 2 := mul_nonneg hx hp.le
  have hmax : (x * log 2) ^ 2 ≤ 1 / 8 := by
    have hsmall : x * log 2 ≤ 7 / 20 := by
      linarith only [mul_le_mul_of_nonneg_right h hp.le, Real.log_two_lt_d9]
    exact (pow_le_pow_left₀ ht hsmall 2).trans (by norm_num)
  have h₁ : 53 / 320 * (x * log 2) ^ 3 ≤ x * log 2 - sin (x * log 2) := by
    linarith only [sin_le_sub_cube_add_pow_five ht,
      mul_le_mul_of_nonneg_right hmax (pow_nonneg ht 3)]
  have h₂ : x * log 2 - sin (x * log 2) ≤ 1 / 48 * (x * log 2) := by
    rcases ht.eq_or_lt with hz | hz
    · rw [← hz, sin_zero]
      norm_num
    linarith only [Real.sin_gt_sub_cube hz, mul_le_mul_of_nonneg_right hmax ht]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₁ hx],
    by linarith only [mul_le_mul_of_nonneg_left h₂ hx]⟩

private theorem scalar_gap {x : ℝ} (h : |x| ≤ 1 / 2) :
    53 / 320 * log 2 ^ 3 * x ^ 4 ≤ log 2 * x ^ 2 - x * sin (x * log 2) ∧
    log 2 * x ^ 2 - x * sin (x * log 2) ≤ 1 / 48 * log 2 * x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · exact scalar_gap_positive hx ((le_abs_self x).trans h)
  · rw [abs_of_nonpos hx] at h
    simpa [neg_mul, sin_neg, show (-x) ^ 4 = x ^ 4 by ring] using
      scalar_gap_positive (neg_nonneg.mpr hx) h

local notation "K" => Set.Icc (-totalCharge) totalCharge

private theorem two_gap_measure (hQ : totalCharge < 1 / 2)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (he : energy = ∫ x, (x : ℝ) ^ 2 ∂μ)
    (hs : sineLimit 2 = sineSignal μ (log 2)) :
    log 2 * energy - sineLimit 2 =
        (∫ x, log 2 * (x : ℝ) ^ 2 - (x : ℝ) * sin ((x : ℝ) * log 2) ∂μ) ∧
    53 / 320 * log 2 ^ 3 * energy ^ 2 ≤ log 2 * energy - sineLimit 2 ∧
    log 2 * energy - sineLimit 2 ≤ 1 / 48 * log 2 * energy := by
  let X (x : K) : ℝ := (x : ℝ) ^ 2
  let Y (x : K) : ℝ := (x : ℝ) * sin ((x : ℝ) * log 2)
  let d (x : K) := log 2 * X x - Y x
  let C := 53 / 320 * log 2 ^ 3
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ C := by unfold C; positivity
  have hx : Integrable X μ :=
    integrableOn_univ.mp
      ((show Continuous X by unfold X; fun_prop).continuousOn.integrableOn_compact
        isCompact_univ)
  have hy : Integrable Y μ :=
    integrableOn_univ.mp
      ((show Continuous Y by unfold Y; fun_prop).continuousOn.integrableOn_compact
        isCompact_univ)
  have hd : Integrable d μ := (hx.const_mul (log 2)).sub hy
  have he' : (∫ x, X x ∂μ) = energy := he.symm
  have hs' : (∫ x, Y x ∂μ) = sineLimit 2 := by
    rw [hs, sineSignal_real]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      unfold Y
      rw [mul_comm (x : ℝ) (log 2)])
  have hgap : (∫ x, d x ∂μ) = log 2 * energy - sineLimit 2 := by
    unfold d
    rw [integral_sub (hx.const_mul _) hy, integral_const_mul, he', hs']
  have hg (x : K) := scalar_gap (x := (x : ℝ)) ((abs_le.mpr x.property).trans hQ.le)
  refine ⟨hgap.symm, ?_, ?_⟩
  · have hi :=
      ((hx.const_mul (2 * energy)).sub (integrable_const (μ := μ) (energy ^ 2))).const_mul C
    have h : (∫ x, C * (2 * energy * X x - energy ^ 2) ∂μ) ≤ ∫ x, d x ∂μ := by
      refine integral_mono hi hd fun x => ?_
      refine (mul_le_mul_of_nonneg_left ?_ hc).trans (hg x).1
      unfold X
      nlinarith only [sq_nonneg ((x : ℝ) ^ 2 - energy)]
    have hconst : (∫ _x : K, energy ^ 2 ∂μ) = energy ^ 2 := by simp
    rw [integral_const_mul, integral_sub (hx.const_mul _) (integrable_const _),
      integral_const_mul, he', hconst, hgap] at h
    rw [show 2 * energy * energy - energy ^ 2 = energy ^ 2 by ring] at h
    exact h
  · have h : (∫ x, d x ∂μ) ≤ ∫ x, 1 / 48 * log 2 * X x ∂μ :=
      integral_mono hd (hx.const_mul _) (fun x => (hg x).2)
    rwa [hgap, integral_const_mul, he'] at h

/-- The exact prime-two remainder and the two-sided energy comparison.
The same probability law represents every logarithmic sample. -/
theorem two_gap (rh : RiemannHypothesis) :
    ∃ μ : ProbabilityMeasure K,
      (∀ p : ℕ, sineLimit p = sineSignal (μ : Measure K) (Real.log (p : ℝ))) ∧
      energy = (∫ x, (x : ℝ) ^ 2 ∂(μ : Measure K)) ∧
      Real.log 2 * energy = sineLimit 2 +
        (∫ x, Real.log 2 * (x : ℝ) ^ 2 - (x : ℝ) * Real.sin ((x : ℝ) * Real.log 2)
          ∂(μ : Measure K)) ∧
      47 / 48 * Real.log 2 * energy ≤ sineLimit 2 ∧
      sineLimit 2 ≤ Real.log 2 * energy := by
  obtain ⟨μ, hs, he, _, _⟩ := edge_law rh
  obtain ⟨h, hl, hu⟩ := two_gap_measure (totalCharge_lt_half rh)
    (μ : Measure K) he (by simpa using hs 2)
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  have h0 : 0 ≤ 53 / 320 * log 2 ^ 3 * energy ^ 2 := by positivity
  refine ⟨μ, hs, he, ?_, ?_, ?_⟩
  · linarith only [h]
  · linarith only [hu]
  · linarith only [hl, h0]

/-- A strictly positive deficit whenever the limiting energy is positive. -/
theorem two_gap_lower (rh : RiemannHypothesis) :
    53 / 320 * Real.log 2 ^ 3 * energy ^ 2 ≤ Real.log 2 * energy - sineLimit 2 := by
  obtain ⟨μ, hs, he, _, _⟩ := edge_law rh
  exact (two_gap_measure (totalCharge_lt_half rh)
    (μ : Measure K) he (by simpa using hs 2)).2.1

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_gap

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_gap_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_gap_lower

end RiemannResearch.Analysis.QuadraticSelbergWindow
