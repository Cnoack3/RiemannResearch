import RiemannResearch.RH.ParetoSquarefreeDampingConverse
import RiemannResearch.RH.CRTSquarefreeConverse
import RiemannResearch.RH.SquarefreeStageExhaustion
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# Residual convergence along the complete squarefree stages

Source: Squarefree Pareto recursion and its infinite DPP, RH edition,
pp. i and 1. Use the squared distance to the actual divisor-residue space.
No Gram inverse bound or effective approximation rate is needed.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.RH.Pareto.SquarefreeStageExhaustion
open ArithmeticCumulative

def stage (n : ℕ) : Set ThresholdHilbert :=
  {f | hilbertSequence f ∈ divisorResidueSpan (primorialPeriod n)}

def stageError (n : ℕ) := Metric.infDist hilbertOne (stage n) ^ 2

theorem stage_mono : Monotone stage :=
  fun _ _ h _ hf => divisorResidueSpan_mono (primorialPeriod_nested h) hf

theorem stage_nonempty (n : ℕ) : (stage n).Nonempty := by
  refine ⟨0, ?_⟩
  change hilbertSequenceLinear 0 ∈ divisorResidueSpan _
  rw [map_zero]
  exact Submodule.zero_mem _

theorem stageError_antitone : Antitone stageError := by
  intro m n h
  exact pow_le_pow_left₀ Metric.infDist_nonneg
    (Metric.infDist_le_infDist_of_subset (stage_mono h) (stage_nonempty m)) 2

/-- The estimate is simultaneous over every later stage. -/
theorem distance_zero (rh : RiemannHypothesis) :
    Tendsto (fun n => Metric.infDist hilbertOne (stage n)) atTop (𝓝 0) := by
  have hc : hilbertOne ∈ closure (squarefreeCRTSpan : Set ThresholdHilbert) :=
    ResidueMellin.hilbertOne_mem_squarefreeClosure_of_riemannHypothesis rh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨f, hf, hd⟩ := Metric.mem_closure_iff.mp hc ε hε
  obtain ⟨d, hsf, hmem⟩ := (show f ∈ squarefreeCRTSpan from hf)
  filter_upwards [squarefree_eventually_dvd_primorialPeriod d hsf] with n hn
  have hm : f ∈ stage n := divisorResidueSpan_mono hn hmem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.infDist_le_dist_of_mem hm).trans_lt hd

theorem stageError_zero (rh : RiemannHypothesis) :
    Tendsto stageError atTop (𝓝 0) := by
  change Tendsto (fun n => Metric.infDist hilbertOne (stage n) ^ 2) atTop (𝓝 0)
  simpa only [zero_pow (by decide : 2 ≠ 0)] using (distance_zero rh).pow 2

/-- Any nonnegative observation dominated by a fixed multiple of the
squared error is covered. Its own sequence need not be monotone. -/
theorem screened_zero (rh : RiemannHypothesis) {J : ℕ → ℝ} (C : ℝ)
    (hj : ∀ᶠ n in atTop, 0 ≤ J n ∧ J n ≤ C * stageError n) :
    Tendsto J atTop (𝓝 0) ∧ Tendsto (fun n => 1 - stageError n) atTop (𝓝 1) := by
  have he := stageError_zero rh
  exact ⟨squeeze_zero' (hj.mono fun _ h => h.1) (hj.mono fun _ h => h.2)
    (by simpa using he.const_mul C), by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he⟩

/-- info: 'RiemannResearch.RH.Pareto.SquarefreeStageExhaustion.stageError_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageError_antitone

/-- info: 'RiemannResearch.RH.Pareto.SquarefreeStageExhaustion.stageError_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageError_zero

/-- info: 'RiemannResearch.RH.Pareto.SquarefreeStageExhaustion.screened_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms screened_zero

end RiemannResearch.RH.Pareto.SquarefreeStageExhaustion
