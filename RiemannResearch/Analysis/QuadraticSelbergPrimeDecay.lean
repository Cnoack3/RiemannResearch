/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergSeparation
import RiemannResearch.Analysis.QuadraticSelbergAbel
import RiemannResearch.Analysis.QuadraticSelbergSampling
import RiemannResearch.Analysis.QuadraticSelbergPairSeries
import RiemannResearch.Analysis.QuadraticSelbergSignal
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
# Prime power decay and the localized simplicity criterion

Under RH every fixed-frequency average has a limit. Even a single
power of decay of these limits as the prime tends to infinity forces
every one of them to vanish. The arithmetic decay estimate is open.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

open LiCriterion (NontrivialZero)
open Zeta23 SelbergSharp

/-- The actual limiting sample at an integer. The convention on divergent
limits is immaterial by `tendsto_sineLimit` under RH. -/
def sineLimit (n : ℕ) : ℝ := limUnder atTop (sineResponse residual n)

theorem tendsto_sineLimit (rh : RiemannHypothesis) (n : ℕ) :
    Tendsto (sineResponse residual n) atTop (𝓝 (sineLimit n)) := by
  obtain ⟨B,_,μ,ht,_⟩ := exists_sineSignal rh
  unfold sineLimit
  rw [(ht n).limUnder_eq]
  exact ht n

/-- The order of limits is fixed. Each arithmetic average is taken to
infinite length before estimating its dependence on the prime. -/
def PrimePowerDecay : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ p : ℕ in atTop,
    p.Prime → |sineLimit p| ≤ C / (p : ℝ)^δ

theorem prime_decay_iff_localized (rh : RiemannHypothesis) :
    PrimePowerDecay ↔ DilationCap residual 0 := by
  constructor
  · rintro ⟨C,δ,hc,hd,hp⟩
    obtain ⟨B,hB,μ,ht,he⟩ := exists_sineSignal rh
    let ν := (μ : Measure (Set.Icc (-B) B))
    have hl (n : ℕ) : sineLimit n = sineSignal ν (Real.log n) :=
      tendsto_nhds_unique (tendsto_sineLimit rh n) (ht n)
    have hg : ∀ᶠ p : ℕ in atTop, p.Prime →
        |sineSignal ν (Real.log p)| ≤ C / (p : ℝ)^δ := by
      filter_upwards [hp] with p h
      rwa [← hl p]
    apply (localized_iff_simple rh).mpr
    apply energy_zero_iff.mp
    refine he.trans (sample_continuation_zero rh hB ν
      (show 0 < min δ (1/4) from lt_min hd (by norm_num))
      (D := sampleDirichlet (sineSignal ν)) ?_ (fun _ _ => rfl))
    exact fun z hz => sampleDirichlet_analytic _ (sineSignal_bounded ν) hc hd hg hz
  · intro h
    have h0 := residual_zero rh ((localized_iff_simple rh).mp h)
    refine ⟨1, 1, zero_lt_one, zero_lt_one, Eventually.of_forall fun p _ => ?_⟩
    have ht : Tendsto (sineResponse residual p) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ← sineResponse_eq, Complex.zero_im] using
        (Complex.continuous_im.tendsto 0).comp (zero_primeResponse h0 p)
    rw [tendsto_nhds_unique (tendsto_sineLimit rh p) ht, abs_zero]
    positivity

theorem simple_of_prime_decay (rh : RiemannHypothesis) (hp : PrimePowerDecay) : Simple :=
  simple_of_localized rh ((prime_decay_iff_localized rh).mp hp)

theorem all_sine_zero_of_prime_decay (rh : RiemannHypothesis) (hp : PrimePowerDecay)
    (n : ℕ) : Tendsto (sineResponse residual n) atTop (𝓝 0) := by
  have h0 := residual_zero rh ((localized_iff_simple rh).mp ((prime_decay_iff_localized rh).mp hp))
  simpa only [Function.comp_def, ← sineResponse_eq, Complex.zero_im] using
    (Complex.continuous_im.tendsto 0).comp (zero_primeResponse h0 n)

theorem repeated_exceeds_every_power (rh : RiemannHypothesis)
    (ρ : NontrivialZero) (hm : zeroMult ρ.val ≠ 1)
    (C δ : ℝ) (hc : 0 < C) (hd : 0 < δ) :
    ∃ᶠ p : ℕ in atTop, p.Prime ∧ C / (p : ℝ)^δ < |sineLimit p| := by
  by_contra h
  have hp : PrimePowerDecay :=
    ⟨C,δ,hc,hd,(not_frequently.mp h).mono fun p hh hprime =>
      le_of_not_gt fun hgt => hh ⟨hprime,hgt⟩⟩
  exact hm ((localized_iff_simple rh).mp ((prime_decay_iff_localized rh).mp hp) ρ.val ρ.property)

/-- The actual prime-power Abel average vanishes under RH. -/
theorem abel_sineLimit (rh : RiemannHypothesis) :
    Tendsto (fun u : ℝ => (u : ℂ) * ∑' n : ℕ,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (sineLimit n : ℂ) / (n : ℂ) ^ (1 + (u : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,_,μ,ht,_⟩ := exists_sineSignal rh
  let ν := (μ : Measure (Set.Icc (-B) B))
  have hl (n : ℕ) : sineLimit n = sineSignal ν (Real.log n) :=
    tendsto_nhds_unique (tendsto_sineLimit rh n) (ht n)
  simpa only [sampleDirichlet_eq, hl] using abel_cancellation rh ν

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sineLimit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineLimit

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.tendsto_sineLimit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_sineLimit

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.PrimePowerDecay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PrimePowerDecay

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.prime_decay_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_decay_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_of_prime_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_prime_decay

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.all_sine_zero_of_prime_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms all_sine_zero_of_prime_decay

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.repeated_exceeds_every_power' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repeated_exceeds_every_power

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.abel_sineLimit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms abel_sineLimit

end RiemannResearch.Analysis.QuadraticSelbergWindow
