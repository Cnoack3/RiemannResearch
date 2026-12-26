/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergEmpirical
import RiemannResearch.Analysis.QuadraticSelbergPrimeRigidity
import RiemannResearch.Analysis.QuadraticSelbergParseval
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.QuadraticSelbergBlocks
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Arithmetic tests by prime logarithms and by arbitrarily translated blocks

Only the finite localized second von Mangoldt sums enter the tests.
The logarithmic prime theorem uses one common sequence of lengths.
The block theorem allows the initial index to depend on the length.
-/

noncomputable section
open MeasureTheory Filter Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

/-- The finite list of primes may grow arbitrarily slowly relative to the
sample size. All primes in each list use the same length. -/
def PrimeCap : Prop :=
  ∀ n : ℕ, ∃ M : ℕ, n ≤ M ∧ ∀ p : ℕ, p.Prime → p ≤ n →
    ‖primeResponse residual p M‖ ≤ 1 / ((n : ℝ) + 1)

theorem zero_primeResponse {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (p : ℕ) :
    Tendsto (primeResponse b p) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (cesaro_zero (by simpa using hb.abs :
    Tendsto (fun j => |b j|) atTop (𝓝 0)))
  intro M
  unfold primeResponse
  rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  rw [← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero,
    mul_one]

theorem primeCap_zero_energy (rh : RiemannHypothesis) (hp : PrimeCap) : energy = 0 := by
  classical
  choose L hL hsmall using hp
  have htL : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_id
  have hc (p : ℕ) (h : p.Prime) :
      Tendsto (fun n => primeResponse residual p (L n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ) + 1 from le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop p).mono fun n hn => hsmall n p h hn) ht
  obtain ⟨B, hb⟩ := residual_bounded rh
  obtain ⟨μ, n, hn, hu, hv⟩ := empirical_subseq residual hb L
  have hzero := log_prime_rigidity (μ : Measure (Set.Icc (-B) B))
    (fun x => (x : ℝ)) continuous_subtype_val (fun p h =>
      tendsto_nhds_unique (hu p) ((hc p h).comp hn.tendsto_atTop))
  exact (tendsto_nhds_unique ((energy_limit rh).comp
    (htL.comp hn.tendsto_atTop)) hv).trans hzero

theorem prime_iff_localized (rh : RiemannHypothesis) :
    PrimeCap ↔ DilationCap residual 0 := by
  rw [localized_iff_simple rh, ← energy_zero_iff]
  refine ⟨primeCap_zero_energy rh, fun he n => ?_⟩
  have hz := residual_zero rh (energy_zero_iff.mp he)
  have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h : ∀ᶠ M : ℕ in atTop, ∀ p ∈ Finset.range (n + 1),
      ‖primeResponse residual p M‖ ≤ 1 / ((n : ℝ) + 1) := by
    apply (eventually_all_finset _).mpr
    intro p _
    have ht := (zero_primeResponse hz p).norm
    rw [norm_zero] at ht
    exact ht.eventually (ge_mem_nhds hε)
  obtain ⟨M, hM, hs⟩ := ((eventually_ge_atTop n).and h).exists
  exact ⟨M, hM, fun p _ hpn => hs p (Finset.mem_range.mpr (Nat.lt_succ_of_le hpn))⟩

theorem simple_of_primeCap (rh : RiemannHypothesis) (hp : PrimeCap) : Simple :=
  simple_of_localized rh ((prime_iff_localized rh).mp hp)

/-- One finite prime list and one fixed tolerance detect a multiple root
at every sufficiently large upper index. -/
theorem finite_prime_obstruction (rh : RiemannHypothesis)
    (ρ : NontrivialZero) (hm : zeroMult ρ.val ≠ 1) :
    ∃ n : ℕ, ∀ M : ℕ, n ≤ M → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      1 / ((n : ℝ) + 1) < ‖primeResponse residual p M‖ := by
  have hf : ¬PrimeCap := fun hp =>
    hm ((energy_zero_iff.mp (primeCap_zero_energy rh hp)) ρ.val ρ.property)
  unfold PrimeCap at hf
  push Not at hf
  exact hf

def blockCost (J M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), max (residual (J + j)) 0) / ((M + 1 : ℕ) : ℝ)

theorem uniform_obstruction (rh : RiemannHypothesis)
    (ρ : NontrivialZero) (hm : zeroMult ρ.val ≠ 1) :
    ∀ᶠ M : ℕ in atTop, ∀ J : ℕ, charge ρ / 5 ≤ blockCost J M :=
  late_blocks charge angle summable_charge residual (mellin_expansion rh) charge_nonneg ρ
    ((mul_pos (by norm_num) (multiplier_pos ρ.val.im)).trans_le (repeated_charge ρ hm))

def BlockCap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, ∃ J : ℕ, blockCost J M ≤ ε

theorem block_iff_localized (rh : RiemannHypothesis) :
    BlockCap ↔ DilationCap residual 0 := by
  rw [localized_iff_simple rh]
  constructor
  · intro h ρ hz
    by_contra hm
    let z : NontrivialZero := ⟨ρ, hz⟩
    have hp : 0 < charge z :=
      (mul_pos (by norm_num) (multiplier_pos z.val.im)).trans_le (repeated_charge z hm)
    obtain ⟨M, ⟨J, hJ⟩, hu⟩ :=
      ((h (charge z / 10) (by positivity)).and_eventually (uniform_obstruction rh z hm)).exists
    linarith only [hp, hJ, hu J]
  · intro hs ε hε
    have hm : Tendsto (fun j => max (residual j) 0) atTop (𝓝 0) := by
      simpa using (residual_zero rh hs).max (tendsto_const_nhds (x := (0 : ℝ)))
    refine ((cesaro_zero hm).eventually (ge_mem_nhds hε)).frequently.mono fun M hM => ?_
    exact ⟨0, by simpa [blockCost] using hM⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.primeCap_zero_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeCap_zero_energy

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.prime_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_of_primeCap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_primeCap

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.finite_prime_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_prime_obstruction

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.uniform_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_obstruction

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.block_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_iff_localized

end RiemannResearch.Analysis.QuadraticSelbergWindow
