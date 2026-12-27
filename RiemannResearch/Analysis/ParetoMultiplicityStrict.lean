/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityAverage
import RiemannResearch.Analysis.ParetoMultiplicityContact
import RiemannResearch.Analysis.QuadraticSelbergVanishing
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.RH.ParetoGramTransport
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import RiemannResearch.Analysis.ParetoMultiplicityRank
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.Analysis.ParetoMultiplicityJumps
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Strict approximation and its exceptional set

The exceptional heights of any fixed symmetric window are precisely
the positive multiple ordinates. Countability gives almost everywhere
strictness without deciding whether the exceptional set is empty.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 ActualZeroOrdinate SelbergSharp QuadraticSelbergWindow
open RiemannResearch.RH.Pareto.GramTransport ParetoFlag

theorem average_contact_iff (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖average h t - gramFlag t‖ = 1/2 ↔ Jump t := by
  constructor
  · intro he
    by_contra hn
    exact (average_strict rh hh hn).ne he
  · intro ht
    exact (contact rh ht (continuous_average rh hh).continuousAt (average_half rh hh)).1

theorem average_strict_iff (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ‖average h t - gramFlag t‖ < 1/2 ↔ ¬ Jump t :=
  ⟨fun hs ht => hs.ne ((average_contact_iff rh hh t).mpr ht),average_strict rh hh⟩

theorem finite_contacts (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    Set.Finite {t : ℝ | t ≤ T ∧ ‖average h t - gramFlag t‖ = 1/2} := by
  apply ((cutoff T).finite_toSet.image Complex.im).subset
  rintro t ⟨hT,he⟩
  obtain ⟨ρ,hρ,hp,rfl,_⟩ := (average_contact_iff rh hh t).mp he
  exact ⟨ρ,mem_cutoff.mpr ⟨hρ,hp,hT⟩,rfl⟩

theorem average_ae_strict (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ t : ℝ, ‖average h t - gramFlag t‖ < 1/2 := by
  apply ae_iff.mpr
  apply Set.Countable.measure_zero
  apply (Set.countable_iUnion (fun n : ℕ => (finite_contacts rh hh n).countable)).mono
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact mem_iUnion.mpr ⟨n,hn,le_antisymm (average_half rh hh t) (le_of_not_gt ht)⟩

theorem simple_iff_average_strict (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) :
    Simple ↔ ∀ t, ‖average h t - gramFlag t‖ < 1/2 := by
  constructor
  · intro hs t
    apply average_strict rh hh
    intro ht
    obtain ⟨s,hl⟩ := (jump_lost rh ht).exists
    rw [(simple_iff_lost rh).mp hs t] at hl
    exact Nat.not_lt_zero _ hl
  · intro hf
    exact (approximation_iff rh).mp ⟨average h,continuous_average rh hh,hf⟩

theorem response_iff_average_strict (rh : RiemannHypothesis) {h : ℝ} (hh : 0 < h) :
    sineLimit 2 ≤ 0 ↔ ∀ t, ‖average h t - gramFlag t‖ < 1/2 :=
  (simple_iff_two_nonpositive rh).symm.trans (simple_iff_average_strict rh hh)

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.average_contact_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms average_contact_iff

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.average_strict_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms average_strict_iff

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.finite_contacts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_contacts

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.average_ae_strict'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms average_ae_strict

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.simple_iff_average_strict'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_average_strict

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.response_iff_average_strict'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_iff_average_strict

end RiemannResearch.Analysis.ParetoMultiplicity
