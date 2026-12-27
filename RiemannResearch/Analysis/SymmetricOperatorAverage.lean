/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Symmetric moving averages in a real Banach space

For a path of diameter at most one the averages are Lipschitz with
constant 1/(2h). A second, independent bound on the centered second
difference controls the error. Keeping a central interval of constancy
in the integral gives strict improvement over 1/2.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.SymmetricOperatorAverage

open intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Box average, with symmetric half-width h. -/
def mean (f : ℝ → E) (h t : ℝ) : E :=
  (2*h)⁻¹ • ∫ u in t-h..t+h, f u

/-- The error integrand keeps the backward and forward differences together. -/
def pair (f : ℝ → E) (t u : ℝ) : E := (f (t-u) - f t) + (f (t+u) - f t)

variable {f : ℝ → E}
variable (hf : ∀ a b, IntervalIntegrable f volume a b)

include hf

omit [NormedSpace ℝ E] in
private theorem int_plus (t a b : ℝ) :
    IntervalIntegrable (fun x => f (t+x)) volume a b := by
  simpa only [add_sub_cancel_right] using (hf (a+t) (b+t)).comp_add_left t

omit [NormedSpace ℝ E] in
private theorem int_minus (t a b : ℝ) :
    IntervalIntegrable (fun x => f (t-x)) volume a b := by
  simpa only [sub_sub_cancel] using (hf (t-a) (t-b)).comp_sub_left t

theorem shift_identity (h s t : ℝ) :
    mean f h t - mean f h s =
      (2*h)⁻¹ • ∫ u in s..t, f (h+u) - f (-h+u) := by
  rw [mean, mean, ← smul_sub, integral_interval_sub_interval_comm'
    (hf (t-h) (t+h)) (hf (s-h) (s+h)) (hf (t-h) (s-h)),
    integral_sub (int_plus hf h s t) (int_plus hf (-h) s t),
    integral_comp_add_left, integral_comp_add_left]
  simp only [add_comm h, neg_add_eq_sub]

theorem variation {h : ℝ} (hh : 0 < h) (hd : ∀ a b, ‖f a - f b‖ ≤ 1) (s t : ℝ) :
    ‖mean f h t - mean f h s‖ ≤ (2*h)⁻¹ * |t - s| := by
  rw [shift_identity hf, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((norm_integral_le_of_norm_le_const (fun u _ => hd (h+u) (-h+u))).trans_eq
      (one_mul _)) (by positivity)

variable [CompleteSpace E]

theorem error_identity {h : ℝ} (hh : 0 < h) (t : ℝ) :
    mean f h t - f t = (2*h)⁻¹ • ∫ u in (0:ℝ)..h, pair f t u := by
  have hp := int_plus hf t 0 h
  have hm := int_minus hf t 0 h
  have hc : IntervalIntegrable (fun _ : ℝ => f t) volume 0 h := intervalIntegrable_const
  unfold pair
  rw [integral_add (hm.sub hc) (hp.sub hc), integral_sub hm hc, integral_sub hp hc,
    intervalIntegral.integral_const, integral_comp_sub_left, integral_comp_add_left,
    sub_zero, sub_zero, add_zero,
    sub_add_sub_comm, integral_add_adjacent_intervals (hf _ _) (hf _ _), ← add_smul,
    ← two_mul, smul_sub, inv_smul_smul₀ (by positivity : 2*h ≠ 0), mean]

theorem gap_bound {h δ : ℝ} (hh : 0 < h) (hd : 0 ≤ δ) (hle : δ ≤ h)
    (t : ℝ) (hb : ∀ u, 0 ≤ u → ‖pair f t u‖ ≤ 1)
    (hg : ∀ u ∈ Icc 0 δ, pair f t u = 0) :
    ‖mean f h t - f t‖ ≤ (2*h)⁻¹ * (h-δ) := by
  have hi (a b : ℝ) : IntervalIntegrable (pair f t) volume a b :=
    ((int_minus hf t a b).sub intervalIntegrable_const).add
      ((int_plus hf t a b).sub intervalIntegrable_const)
  have hz : (∫ u in (0:ℝ)..δ, pair f t u) = 0 := by
    have he : EqOn (pair f t) (fun _ => 0) (uIcc 0 δ) := by
      rw [uIcc_of_le hd]
      exact fun u hu => hg u hu
    rw [integral_congr he, intervalIntegral.integral_const, smul_zero]
  rw [error_identity hf hh, ← integral_add_adjacent_intervals (hi 0 δ) (hi δ h), hz, zero_add,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ∀ u ∈ uIoc δ h, ‖pair f t u‖ ≤ 1 := by
    rw [uIoc_of_le hle]
    exact fun u hu => hb u (hd.trans hu.1.le)
  simpa only [one_mul, abs_of_nonneg (sub_nonneg.mpr hle)] using
    norm_integral_le_of_norm_le_const he

/-- info: 'RiemannResearch.Analysis.SymmetricOperatorAverage.mean'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mean

/-- info: 'RiemannResearch.Analysis.SymmetricOperatorAverage.pair'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair

/-- info: 'RiemannResearch.Analysis.SymmetricOperatorAverage.shift_identity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_identity

/-- info: 'RiemannResearch.Analysis.SymmetricOperatorAverage.variation'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms variation

/-- info: 'RiemannResearch.Analysis.SymmetricOperatorAverage.error_identity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms error_identity

/-- info: 'RiemannResearch.Analysis.SymmetricOperatorAverage.gap_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gap_bound

end RiemannResearch.Analysis.SymmetricOperatorAverage
