/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergSigned
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.QuadraticSelbergSeparation
import RiemannResearch.Analysis.QuadraticSelbergSignal
import RiemannResearch.Analysis.QuadraticSelbergPairSeries
import RiemannResearch.Analysis.QuadraticSelbergFixedPrime
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# A signed prime sum criterion for simplicity

First take the limiting sine average for each prime. Then sum those real
numbers with weights log p. Power cancellation of this signed sum, for any
single exponent less than one, forces vanishing at every fixed prime under RH.
The required estimate is open.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

/-- The absolute value is taken after summing over the primes through N. -/
def SignedPrimeSaving : Prop :=
  ∃ C r : ℝ, 0 < C ∧ r < 1 ∧ ∀ᶠ N : ℕ in atTop,
    |signedPrimeSum sineLimit N| ≤ C * (N : ℝ) ^ r

theorem signed_prime_iff_localized (rh : RiemannHypothesis) :
    SignedPrimeSaving ↔ DilationCap residual 0 := by
  constructor
  · rintro ⟨C, r, hc, hr, hp⟩
    obtain ⟨B, hB, μ, ht, he⟩ := exists_sineSignal rh
    let ν := (μ : Measure (Set.Icc (-B) B))
    have hl : sineLimit = (fun n : ℕ => sineSignal ν (Real.log n)) :=
      funext fun n => tendsto_nhds_unique (tendsto_sineLimit rh n) (ht n)
    rw [hl] at hp
    obtain ⟨d, hd, D, hD, h⟩ :=
      signed_sample_continuation _ (sineSignal_bounded ν) hc hr hp
    exact (localized_iff_simple rh).mpr (energy_zero_iff.mp
      (he.trans (sample_continuation_zero rh hB ν hd (D := D) hD h)))
  · intro h
    have hv (n : ℕ) : sineLimit n = 0 :=
      tendsto_nhds_unique (tendsto_sineLimit rh n)
        (all_sine_zero_of_prime_decay rh ((prime_decay_iff_localized rh).mpr h) n)
    exact ⟨1, 0, zero_lt_one, zero_lt_one, Eventually.of_forall fun N => by
      simp [signedPrimeSum, hv]⟩

theorem all_sine_zero_of_signed_prime (rh : RiemannHypothesis) (hp : SignedPrimeSaving)
    (n : ℕ) : Tendsto (sineResponse residual n) atTop (𝓝 0) :=
  all_sine_zero_of_prime_decay rh
    ((prime_decay_iff_localized rh).mpr ((signed_prime_iff_localized rh).mp hp)) n

theorem simple_of_signed_prime (rh : RiemannHypothesis) (hp : SignedPrimeSaving) : Simple :=
  simple_of_localized rh ((signed_prime_iff_localized rh).mp hp)

/-- One multiple zero would prevent every fixed power saving even for the signed sum. -/
theorem repeated_signed_prime (rh : RiemannHypothesis)
    (ρ : NontrivialZero) (hm : zeroMult ρ.val ≠ 1)
    (C r : ℝ) (hc : 0 < C) (hr : r < 1) :
    ∃ᶠ N : ℕ in atTop, C * (N : ℝ) ^ r < |signedPrimeSum sineLimit N| := by
  by_contra h
  have hp : SignedPrimeSaving :=
    ⟨C, r, hc, hr, (not_frequently.mp h).mono fun _ hh => le_of_not_gt hh⟩
  exact hm ((localized_iff_simple rh).mp ((signed_prime_iff_localized rh).mp hp)
    ρ.val ρ.property)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.SignedPrimeSaving' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SignedPrimeSaving

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.signed_prime_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_prime_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.all_sine_zero_of_signed_prime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_sine_zero_of_signed_prime

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_of_signed_prime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_signed_prime

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.repeated_signed_prime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeated_signed_prime

end RiemannResearch.Analysis.QuadraticSelbergWindow
