/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ParetoMultiplicityDensity
import RiemannResearch.Analysis.ParetoMultiplicityParseval
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.RH.ParetoGramTransport
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# What the scalar density and response bounds can exclude

The response floor times the *entire* boundary count tends to zero.
For any positive response, even the full count fits both upper bounds
at all sufficiently large heights after doubling the density constant.
This compares estimates only. It makes no assertion of independence
or of the existence of a multiple zero.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open QuadraticSelbergWindow RiemannResearch.RH.Pareto.GramTransport

private theorem floor_fraction (T : ℝ) :
    responseFloor T =
      (47 / 6 * Real.log 2 * (3 - 2 * Real.sqrt 2)^2) / (1/4 + T^2)^2 := by
  rw [responseFloor,lowerWeight,div_pow,← mul_div_assoc]

/-- Even counting all occurrences, the finite-cutoff lower bound for
the prime-two response loses its force at infinity. -/
theorem floor_total_limit (rh : RiemannHypothesis) :
    Tendsto (fun T : ℝ => responseFloor T * ((Fintype.card (Roots T) : ℝ) + lost T))
      atTop (𝓝 0) := by
  obtain ⟨C,hc,hb⟩ := ingham_selberg_budget rh
  let A : ℝ := 47 / 6 * Real.log 2 * (3 - 2 * Real.sqrt 2)^2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ A := by unfold A; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_gt_atTop (A*C/ε)] with T ht hT
  have ht0 : 0 < T := by linarith
  have hf := responseFloor_pos T
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),floor_fraction,div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)]
  have hn : (Fintype.card (Roots T) : ℝ) + lost T ≤ C * T^2 := by
    apply (hb T ht).trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply (min_le_left _ _).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos ht0).trans
      (by linarith)) ht0.le
  have ht2 : T ≤ T^2 := by nlinarith
  calc
    A * ((Fintype.card (Roots T) : ℝ) + lost T)
        ≤ A * (C*T^2) := mul_le_mul_of_nonneg_left hn ha
    _ = A*C * T^2 := (mul_assoc _ _ _).symm
    _ < T*ε * T^2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hT) (by positivity)
    _ = ε * (T * T^2) := by ring
    _ ≤ ε * (1/4 + T^2)^2 := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact (mul_le_mul_of_nonneg_right ht2 (sq_nonneg T)).trans
        (by nlinarith [sq_nonneg T])

/-- The same two scalar majorants as in joint_budget, now tested on
the total number of occurrences instead of the nullity. -/
theorem eventual_total_fits (rh : RiemannHypothesis) (hs : 0 < sineLimit 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      (Fintype.card (Roots T) : ℝ) + lost T ≤ min (sineLimit 2 / responseFloor T)
        (C * min (T * Real.log T) (T * (Real.log T)^3) - Fintype.card (Roots T)) := by
  obtain ⟨C,hc,hb⟩ := ingham_selberg_budget rh
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),(floor_total_limit rh).eventually
    (gt_mem_nhds hs)] with T ht he
  refine le_min ?_ ?_
  · rw [le_div_iff₀ (responseFloor_pos T),mul_comm]
    exact le_of_lt he
  · rw [mul_assoc]
    linarith only [hb T ht, Nat.cast_nonneg (α := ℝ) (lost T)]

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.floor_total_limit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_total_limit

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.eventual_total_fits'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventual_total_fits

end RiemannResearch.Analysis.ParetoMultiplicity
