/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ParetoMultiplicityParseval
import RiemannResearch.Analysis.ParetoMultiplicityRank
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.VerticalWindowWitness
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.Normed.Operator.Basic
import Lean.Util.CollectAxioms

/-!
# Exact constant flags on certified intervals

A sufficiently small prime-two response controls all cutoffs through a
given height. The first explicit interval also follows directly from
the vertical window certificate under RH alone.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 ActualZeroOrdinate QuadraticSelbergWindow
open RiemannResearch.RH.Pareto ParetoFlag

/-- Strict smallness at one scale excludes every lost direction there. -/
theorem lost_zero_of_response (rh : RiemannHypothesis) {T : ℝ}
    (hs : sineLimit 2 < responseFloor T) : lost T = 0 := by
  by_contra h
  have hm : (1 : ℝ) ≤ lost T := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact hs.not_ge ((le_mul_of_one_le_right (responseFloor_pos T).le hm).trans
    (response_lost rh T))

/-- The rank-one constant operator agrees at all earlier cutoffs as well. -/
theorem gramFlag_of_lost_zero (rh : RiemannHypothesis) {T : ℝ}
    (h : lost T = 0) {t : ℝ} (ht : t ≤ T) : gramFlag t = flag 1 := by
  have h0 : lost t = 0 := by
    apply (lost_zero_iff rh t).mpr
    intro z hz
    obtain ⟨hn, hp, hu⟩ := mem_cutoff.mp hz
    exact (lost_zero_iff rh T).mp h z (mem_cutoff.mpr ⟨hn, hp, hu.trans ht⟩)
  simp [gramFlag, h0]

theorem gramFlag_of_response (rh : RiemannHypothesis) {T : ℝ}
    (hs : sineLimit 2 < responseFloor T) {t : ℝ} (ht : t ≤ T) :
    gramFlag t = flag 1 :=
  gramFlag_of_lost_zero rh (lost_zero_of_response rh hs) ht

/-- An explicit interval obtained without any response hypothesis. -/
theorem gramFlag_through_2583 (rh : RiemannHypothesis) {t : ℝ} (ht : t ≤ 2583 / 100) :
    gramFlag t = flag 1 :=
  gramFlag_of_lost_zero rh
    ((lost_zero_iff rh _).mpr (VerticalWindows.simple_through_2583 rh)) ht

/-- One norm-continuous family works on every certified interval. -/
theorem constant_on_certified (rh : RiemannHypothesis) :
    ∃ F : ℝ → ThresholdHilbert →L[ℝ] ThresholdHilbert, Continuous F ∧
      ∀ T : ℝ, T ≤ 2583 / 100 ∨ sineLimit 2 < responseFloor T →
        ∀ t ≤ T, ‖F t - gramFlag t‖ = 0 := by
  refine ⟨fun _ => flag 1, continuous_const, ?_⟩
  intro T h t ht
  have he : gramFlag t = flag 1 :=
    h.elim (fun hT => gramFlag_through_2583 rh (ht.trans hT))
      (fun hs => gramFlag_of_response rh hs ht)
  rw [he, sub_self, norm_zero]

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_zero_of_response'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_zero_of_response

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.gramFlag_of_lost_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gramFlag_of_lost_zero

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.gramFlag_of_response'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gramFlag_of_response

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.gramFlag_through_2583'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gramFlag_through_2583

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.constant_on_certified'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constant_on_certified

end RiemannResearch.Analysis.ParetoMultiplicity
