/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SymmetricOperatorAverage
import RiemannResearch.RH.PhysicalHeadResidualLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.ParetoMultiplicityRank
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.Analysis.ParetoMultiplicityJumps
import RiemannResearch.Analysis.ParetoFlagMidpoint
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Global continuous approximation of the Pareto occurrence flag

The same symmetric window is used at every height. Its size need
not be smaller than any gap between zeros. The comparison of the
two sides of the window uses orthogonality of the flag increments.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open RiemannResearch.RH.Pareto ParetoFlag ProjectionMidpoint
open SymmetricOperatorAverage

local notation "H" => ThresholdHilbert

/-- The operator itself is a Bochner integral in the operator norm. -/
def average (h t : ℝ) : H →L[ℝ] H := SymmetricOperatorAverage.mean gramFlag h t

theorem gramFlag_diameter (s t : ℝ) : ‖gramFlag s - gramFlag t‖ ≤ 1 := by
  unfold gramFlag
  by_cases h : lost s + 1 = lost t + 1
  · rw [h, sub_self, norm_zero]
    exact zero_le_one
  · exact (flag_norm_sub h).le

theorem gramFlag_integrable (rh : RiemannHypothesis) (a b : ℝ) :
    IntervalIntegrable gramFlag volume a b := by
  have hm : StronglyMeasurable gramFlag := by
    have hc : Continuous (fun n : ℕ => flag (n+1)) := continuous_of_discreteTopology
    exact hc.stronglyMeasurable.comp_measurable (lost_mono rh).measurable
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    hm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  change ‖gramFlag t‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (CoupledResidual.physicalHead (lost t + 1)).norm_starProjection_apply_le x

theorem average_variation (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) (s t : ℝ) :
    ‖average h t - average h s‖ ≤ (2*h)⁻¹ * |t - s| :=
  variation (gramFlag_integrable rh) hh gramFlag_diameter s t

theorem continuous_average (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) :
    Continuous (average h) := by
  have hl : LipschitzWith ⟨(2*h)⁻¹, by positivity⟩ (average h) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [dist_eq_norm, Real.dist_eq]
    exact average_variation rh hh s t
  exact hl.continuous

private theorem flag_pair (rh : RiemannHypothesis) (t u : ℝ) (hu : 0 ≤ u) :
    ‖SymmetricOperatorAverage.pair gramFlag t u‖ ≤ 1 := by
  have hm := lost_mono rh
  exact flag_three (Nat.add_le_add_right (hm (sub_le_self t hu)) 1)
    (Nat.add_le_add_right (hm (le_add_of_nonneg_right hu)) 1)

/-- A central interval of constancy saves its full fraction of the half bound. -/
theorem average_gap (rh : RiemannHypothesis) {h δ : ℝ} (hh : 0 < h)
    (hd : 0 ≤ δ) (hu : δ ≤ h) (t : ℝ)
    (hg : ∀ s, |s - t| ≤ δ → lost s = lost t) :
    ‖average h t - gramFlag t‖ ≤ (2*h)⁻¹ * (h-δ) := by
  apply gap_bound (gramFlag_integrable rh) hh hd hu t (flag_pair rh t)
  intro u hmem
  have ha : lost (t-u) = lost t :=
    hg _ (abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
  have hb : lost (t+u) = lost t :=
    hg _ (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
  simp [SymmetricOperatorAverage.pair, gramFlag, ha, hb]

theorem average_half (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖average h t - gramFlag t‖ ≤ 1/2 := by
  have hg : ∀ s, |s - t| ≤ 0 → lost s = lost t := by
    intro s hs
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp hs)]
  apply le_trans (average_gap rh hh le_rfl hh.le t hg)
  rw [sub_zero, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

theorem average_strict (rh : RiemannHypothesis) {h t : ℝ} (hh : 0 < h)
    (ht : ¬ Jump t) : ‖average h t - gramFlag t‖ < 1/2 := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (locally_lost rh ht)
  let δ := min h (r/2)
  have hd : 0 < δ := lt_min hh (by positivity)
  have hg : ∀ s, |s - t| ≤ δ → lost s = lost t := by
    intro s hs
    apply he
    rw [Real.dist_eq]
    exact hs.trans_lt ((min_le_right h _).trans_lt (by linarith))
  apply lt_of_le_of_lt (average_gap rh hh hd.le (min_le_left _ _) t hg)
  rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
  linarith

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.average'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms average

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.gramFlag_diameter'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gramFlag_diameter

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.gramFlag_integrable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gramFlag_integrable

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.average_variation'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms average_variation

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.continuous_average'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_average

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.average_gap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms average_gap

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.average_half'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms average_half

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.average_strict'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms average_strict

end RiemannResearch.Analysis.ParetoMultiplicity
