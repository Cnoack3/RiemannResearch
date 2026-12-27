/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualZeroSublinearEnergy
import RiemannResearch.Analysis.ActualSelbergSlopeRH
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.RH.ParetoGramTransport
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# What the inclusive Ingham and Selberg bounds control

At the boundary the count is the sum of the number of distinct roots
and the dimension lost by the occurrence Gram matrix. Beyond the
boundary the count is zero. Neither term is discarded from the identity.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 ActualZeroOrdinate RiemannResearch.RH.Pareto.GramTransport

theorem boundary (rh : RiemannHypothesis) (T σ : ℝ) :
    rightInclusiveCount T σ =
      if σ ≤ 1 / 2 then (Fintype.card (Roots T) : ℝ) + lost T else 0 := by
  have h := lost_identity rh T
  unfold rightInclusiveCount realSum
  split
  next hs =>
    have he : (Fintype.card (Roots T) : ℝ) + lost T = Ncount 0 T := by linarith
    rw [he, count_eq_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    simp only [RH_implies_on_line rh (mem_cutoff.mp hρ).1, if_pos hs, mul_one]
  next hs =>
    apply Finset.sum_eq_zero
    intro ρ hρ
    simp only [RH_implies_on_line rh (mem_cutoff.mp hρ).1, if_neg hs, mul_zero]

theorem ingham_selberg_budget (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (Fintype.card (Roots T) : ℝ) + lost T ≤
        C * min (T * Real.log T) (T * (Real.log T)^3) := by
  obtain ⟨C, hc, he⟩ := selberg_ingham_envelope
  refine ⟨C,hc,fun T ht => ?_⟩
  have h := he T ht (1/2) ⟨le_rfl, by norm_num⟩
  rw [boundary rh, if_pos le_rfl] at h
  norm_num at h ⊢
  exact h

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.boundary'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundary

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.ingham_selberg_budget'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ingham_selberg_budget

end RiemannResearch.Analysis.ParetoMultiplicity
