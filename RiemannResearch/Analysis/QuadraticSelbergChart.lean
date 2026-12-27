/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergEdge
import RiemannResearch.Analysis.QuadraticSelbergCauchy
import RiemannResearch.Analysis.QuadraticSelbergPairIntegral
import RiemannResearch.Analysis.PositiveLaplaceContinuation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# A positive Laplace expansion at the outer endpoint

The change of variable z = i B / exp(w) turns 1 minus the paired pole
integral into the Laplace series of the normalized even moments. We use
the series strictly to the left of zero and above the original segment.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

open RiemannResearch.Analysis.PositiveLaplace

def edgeChart (B : ℝ) (w : ℂ) : ℂ := (B : ℂ) * Complex.I / Complex.exp w

theorem edgeChart_analytic (B : ℝ) (w : ℂ) : AnalyticAt ℂ (edgeChart B) w :=
  analyticAt_const.div analyticAt_id.cexp (Complex.exp_ne_zero w)

theorem edgeChart_above {B u : ℝ} (hB : 0 < B) (hu : u < 0) :
    B < (edgeChart B (u : ℂ)).im := by
  rw [edgeChart, ← Complex.ofReal_exp, Complex.div_ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, lt_div_iff₀ (Real.exp_pos _)]
  exact mul_lt_of_lt_one_right hB (Real.exp_lt_one_iff.mpr hu)

variable {B : ℝ}
local notation "K" => Set.Icc (-B) B

def edgeMoment (μ : Measure K) (n : ℕ) : ℝ := ∫ x, ((x : ℝ) / B) ^ (2*n) ∂μ

def edgeRate (n : ℕ) : ℝ := ((2*n : ℕ) : ℝ)

private def ratio (B x : ℝ) (w : ℂ) := (((x / B : ℝ) : ℂ) * Complex.exp w) ^ 2

private theorem ratio_le (hB : 0 < B) (x : K) (w : ℂ) :
    ‖ratio B x w‖ ≤ Real.exp w.re ^ 2 := by
  rw [ratio, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hB,
    Complex.norm_exp]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hB).mpr (abs_le.mpr x.property))) _

private theorem ratio_identity (hB : 0 < B) (x : K) {w : ℂ}
    (hw : w.re < 0) (hc : B < (edgeChart B w).im) :
    1 - sinePair (fun s => 1 / s) (edgeChart B w) x = (1 - ratio B x w)⁻¹ := by
  have hne : 1 - ratio B x w ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh : ‖ratio B x w‖ < 1 := (ratio_le hB x w).trans_lt
      (pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hw) (by norm_num))
    rw [← he, norm_one] at hh
    exact lt_irrefl _ hh
  have hm : edgeChart B w - ((x : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    rw [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, Complex.zero_im] at h
    linarith only [h, hc, x.property.2]
  have hp : edgeChart B w + ((x : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.zero_im] at h
    linarith only [h, hc, x.property.1]
  rw [← one_div (1 - ratio B x w), eq_div_iff hne, sinePair]
  have hb := Complex.ofReal_ne_zero.mpr hB.ne'
  have he := Complex.exp_ne_zero w
  unfold ratio
  rw [Complex.ofReal_div]
  field_simp
  unfold edgeChart
  field_simp
  ring_nf
  simp
  ring

private theorem term_integral (μ : Measure (Set.Icc (-B) B))
    (w : ℂ) (n : ℕ) :
    (∫ x : K, ratio B x w ^ n ∂μ) = PositiveLaplace.term (edgeMoment μ n) (edgeRate n) w := by
  simp only [ratio, ← pow_mul, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
  rw [integral_mul_const, integral_complex_ofReal, PositiveLaplace.term,
    edgeRate, Complex.ofReal_natCast, Nat.cast_mul, mul_assoc, mul_left_comm]
  rfl

/-- The positive moment series recovers the Cauchy integral off the segment. -/
theorem edge_hasSum (μ : Measure (Set.Icc (-B) B)) [IsProbabilityMeasure μ]
    (hB : 0 < B) {w : ℂ} (hw : w.re < 0)
    (hc : B < (edgeChart B w).im) :
    HasSum (fun n => PositiveLaplace.term (edgeMoment μ n) (edgeRate n) w)
      (1 - poleTransform μ (edgeChart B w)) := by
  let q := Real.exp w.re ^ 2
  have hq : q < 1 :=
    pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr hw) (by norm_num)
  let f := fun x : K => sinePair (fun s => 1 / s) (edgeChart B w) x
  have hi : Integrable f μ := by
    apply pair_integrable
    intro x
    have hd (u : ℂ) (hu : 0 < u.im) : AnalyticAt ℂ (fun s => 1 / s) u :=
      analyticAt_const.div analyticAt_id (show u ≠ 0 by rintro rfl; simp at hu)
    constructor
    · apply hd
      rw [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re]
      exact sub_pos.mpr (lt_of_le_of_lt x.property.2 hc)
    · apply hd
      rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
      linarith only [hc, x.property.1]
  have h := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun n (x : K) => ratio B x w ^ n) (f := fun x : K => 1 - f x)
    (fun (n : ℕ) (_ : K) => q ^ n)
    (fun n => by apply Continuous.aestronglyMeasurable; unfold ratio; fun_prop)
    (fun n => Eventually.of_forall fun x => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ratio_le hB x w) n)
    (Eventually.of_forall fun _ => summable_geometric_of_lt_one (sq_nonneg _) hq)
    (integrable_const _)
    (Eventually.of_forall fun x => by
      unfold f
      rw [ratio_identity hB x hw hc]
      exact hasSum_geometric_of_norm_lt_one ((ratio_le hB x w).trans_lt hq))
  simp_rw [term_integral] at h
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at h
  exact h

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.edgeChart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeChart

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.edgeChart_analytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeChart_analytic

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.edgeChart_above' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeChart_above

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.edgeMoment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeMoment

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.edgeRate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeRate

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.edge_hasSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge_hasSum

end RiemannResearch.Analysis.QuadraticSelbergWindow
