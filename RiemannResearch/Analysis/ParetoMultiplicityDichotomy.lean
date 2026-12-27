/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityOrigin
import RiemannResearch.Analysis.ParetoMultiplicityParseval
import RiemannResearch.Analysis.ParetoMultiplicityCertified
import RiemannResearch.Analysis.ParetoMultiplicityAverage
import RiemannResearch.Analysis.ParetoMultiplicityStrict
import RiemannResearch.Analysis.ParetoMultiplicityRank
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ParetoMultiplicityJumps
import RiemannResearch.Analysis.QuadraticSelbergVanishing
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.ParetoGramTransport
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# The moving average and the joint density and response bounds

A single multiple ordinate forces both budgets to accommodate a lost
direction at every larger cutoff. The first such ordinate would be
recoverable exactly from the margin at height zero.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open SelbergSharp QuadraticSelbergWindow ParetoFlag
open RiemannResearch.RH.Pareto.GramTransport

theorem lost_pos_of_jump (rh : RiemannHypothesis) {γ T : ℝ} (hj : Jump γ)
    (hu : γ ≤ T) : 0 < lost T := by
  obtain ⟨s,hs⟩ := (jump_lost rh hj).exists
  exact (Nat.zero_le _).trans_lt (hs.trans_le (lost_mono rh hu))

theorem jump_above_2583 (rh : RiemannHypothesis) {γ : ℝ} (hj : Jump γ) :
    2583 / 100 < γ := by
  by_contra! h
  have hp := lost_pos_of_jump rh hj le_rfl
  have he := gramFlag_through_2583 rh h
  have hr := gramFlag_rank γ
  rw [he,flag_rank] at hr
  omega

theorem average_strict_through_2583 (rh : RiemannHypothesis) {h t : ℝ}
    (hh : 0 < h) (ht : t ≤ 2583 / 100) : ‖average h t - gramFlag t‖ < 1/2 :=
  average_strict rh hh (fun hj => ht.not_gt (jump_above_2583 rh hj))

/-- A first contact, if present, persists in both cumulative bounds
and equals the eventual scaled margin at the origin. -/
theorem first_contact_budget (rh : RiemannHypothesis) (hs : ¬ Simple) :
    ∃ γ C : ℝ, 2583 / 100 < γ ∧ 0 < C ∧ IsLeast {t | Jump t} γ ∧
      (∀ h : ℝ, 0 < h → reach h = min h γ) ∧
      ∀ T : ℝ, γ ≤ T →
        1 ≤ min (sineLimit 2 / responseFloor T)
          (C * min (T * Real.log T) (T * (Real.log T)^3) - Fintype.card (Roots T)) := by
  obtain ⟨γ,hg⟩ := first_jump rh hs
  have hp := jump_above_2583 rh hg.1
  obtain ⟨C,hc,hb⟩ := joint_budget rh
  refine ⟨γ,C,hp,hc,hg,fun _ hh => reach_first rh hg hh,fun T ht => ?_⟩
  have h1 : 1 ≤ lost T := lost_pos_of_jump rh hg.1 ht
  exact le_trans (by exact_mod_cast h1) (hb T (by linarith))

/-- The arithmetic criterion is exactly unbounded scaled margin, with
no demand for a fixed positive margin as the width tends to infinity. -/
theorem response_iff_reach (rh : RiemannHypothesis) :
    sineLimit 2 ≤ 0 ↔ ∀ B : ℝ, ∃ h : ℝ, 0 < h ∧ B < reach h :=
  (simple_iff_two_nonpositive rh).symm.trans (simple_iff_reach rh)

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_pos_of_jump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_pos_of_jump

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.jump_above_2583'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jump_above_2583

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.average_strict_through_2583'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms average_strict_through_2583

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.first_contact_budget'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_contact_budget

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.response_iff_reach'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_iff_reach

end RiemannResearch.Analysis.ParetoMultiplicity
