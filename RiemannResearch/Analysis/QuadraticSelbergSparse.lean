/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergJensen
import RiemannResearch.Analysis.QuadraticSelbergFixedPrime
import RiemannResearch.Analysis.QuadraticSelbergEmpirical
import RiemannResearch.Analysis.QuadraticSelbergSamples
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergParseval
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# How many logarithmic samples can miss a multiple zero?

The Jensen bound applies to any distinct integers at least two.
The sample counts needed for simplicity can grow much more slowly
than the number of primes up to the cutoff.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

/-- A multiple zero allows at most logarithmically many integers where
the real sine statistic can be arbitrarily small at late cutoffs. -/
theorem sparse_vanishing (rh : RiemannHypothesis)
    (ρ : NontrivialZero) (hm : zeroMult ρ.val ≠ 1) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ,
      (∀ p ∈ S, 2 ≤ p ∧ p ≤ N ∧ smallSine p) →
      (S.card : ℝ) ≤ C * (H + Real.log N) := by
  classical
  obtain ⟨B, hb⟩ := residual_bounded rh
  obtain ⟨μ, n, hn, hu, hv⟩ := empirical_subseq residual hb id
  have he := tendsto_nhds_unique ((energy_limit rh).comp hn.tendsto_atTop) hv
  have hq : 0 < charge ρ :=
    (mul_pos (by norm_num) (multiplier_pos ρ.val.im)).trans_le (repeated_charge ρ hm)
  have hp : 0 < ∫ x, (x : ℝ)^2 ∂(μ : Measure (Set.Icc (-B) B)) :=
    ((show 0 < charge ρ ^ 2 / 2 by positivity).trans_le (energy_lower ρ)).trans_eq he
  obtain ⟨C, H, hc, hh, hbound⟩ := sine_zero_bound (μ : Measure (Set.Icc (-B) B)) hp
  refine ⟨C, H, hc, hh, ?_⟩
  intro N hn' S hs
  let L : ℕ → ℝ := fun p => Real.log (p : ℝ)
  have hL (p : ℕ) (h : p ∈ S) : 1 < (p : ℝ) := by
    exact_mod_cast (show 1 < p from (hs p h).1)
  have hi : Set.InjOn L (S : Set ℕ) := by
    intro p hp' q hq' heq
    change Real.log (p : ℝ) = Real.log (q : ℝ) at heq
    have ht := congrArg Real.exp heq
    rw [Real.exp_log (zero_lt_one.trans (hL p hp')),
      Real.exp_log (zero_lt_one.trans (hL q hq'))] at ht
    exact_mod_cast ht
  have hT : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have h := hbound (Real.log (N : ℝ)) hT (S.image L) (by
    intro t ht
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨_, hpn, hsmall⟩ := hs p hp'
    exact ⟨Real.log_pos (hL p hp'),
      Real.log_le_log (zero_lt_one.trans (hL p hp')) (by exact_mod_cast hpn),
      imaginary_zero rh hsmall hn (hu p)⟩)
  rwa [Finset.card_image_iff.mpr hi] at h

/-- It suffices to find sets of vanishing frequencies with unbounded
cardinality relative to one plus the logarithm of the largest index. -/
def ManySmall : Prop :=
  ∀ A : ℝ, 0 < A → ∃ N : ℕ, 2 ≤ N ∧ ∃ S : Finset ℕ,
    (∀ p ∈ S, 2 ≤ p ∧ p ≤ N ∧ smallSine p) ∧ A * (1 + Real.log N) < (S.card : ℝ)

theorem localized_of_manySmall (rh : RiemannHypothesis) (h : ManySmall) :
    DilationCap residual 0 := by
  apply (localized_iff_simple rh).mpr
  intro ρ hz
  by_contra hm
  obtain ⟨C, H, hc, hh, hb⟩ := sparse_vanishing rh ⟨ρ,hz⟩ hm
  obtain ⟨N, hn, S, hs, hS⟩ := h (C * (H + 1)) (by positivity)
  have ht : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hle : C * (H + Real.log (N : ℝ)) ≤ C * (H + 1) * (1 + Real.log (N : ℝ)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hh.le ht]) hc.le
  exact (not_lt_of_ge ((hb N hn S hs).trans hle)) hS

theorem manySmall_iff_localized (rh : RiemannHypothesis) :
    ManySmall ↔ DilationCap residual 0 := by
  refine ⟨localized_of_manySmall rh, ?_⟩
  intro h A hA
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * A + 3)
  let f : ℕ → ℕ := fun n => n + 2
  have hi : Function.Injective f := fun _ _ h' => Nat.add_right_cancel h'
  refine ⟨(k + 2) * (k + 2), by nlinarith, (Finset.range (k * k)).image f, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hlt := Finset.mem_range.mp hj
    refine ⟨by unfold f; omega, by unfold f; nlinarith, ?_⟩
    intro ε hε
    have ht := (zero_primeResponse (residual_zero rh ((localized_iff_simple rh).mp h)) (f j)).norm
    rw [norm_zero] at ht
    apply ((ht.eventually (ge_mem_nhds hε)).frequently).mono
    intro M hM
    rw [sineResponse_eq]
    exact (Complex.abs_im_le_norm _).trans hM
  · rw [Finset.card_image_of_injective _ hi, Finset.card_range]
    push_cast
    have hpos : 0 < (k : ℝ) + 2 := by positivity
    rw [Real.log_mul hpos.ne' hpos.ne']
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hle : 1 + (Real.log ((k : ℝ) + 2) + Real.log ((k : ℝ) + 2)) ≤ 3 * (k : ℝ) := by
      linarith only [hlog, hk, hA]
    refine (mul_le_mul_of_nonneg_left hle hA.le).trans_lt ?_
    nlinarith only [mul_lt_mul_of_pos_right hk (show 0 < (k : ℝ) by linarith), hA, hk]

theorem simple_of_manySmall (rh : RiemannHypothesis) (h : ManySmall) : Simple :=
  simple_of_localized rh (localized_of_manySmall rh h)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sparse_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparse_vanishing

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_of_manySmall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_manySmall

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.manySmall_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms manySmall_iff_localized

end RiemannResearch.Analysis.QuadraticSelbergWindow
