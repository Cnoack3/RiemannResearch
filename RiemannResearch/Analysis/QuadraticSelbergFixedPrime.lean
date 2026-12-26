/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergSine
import RiemannResearch.Analysis.QuadraticSelbergParseval
import RiemannResearch.Analysis.QuadraticSelbergMoments
import RiemannResearch.Analysis.QuadraticSelbergResponse
import RiemannResearch.Analysis.QuadraticSelbergEmpirical
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergSamples
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergTilt
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# One fixed logarithmic prime sample detects a multiple zero

Convergence for each fixed sample lets different primes use unrelated
subsequences. In particular, a hypothetical multiple zero would force
a positive lower bound at one prime for all sufficiently large cutoffs.
The prime is existential and the test is nonlinear in the localized sums.
-/

noncomputable section
open Filter Zeta23 MeasureTheory
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open ActualZeroOrdinate SelbergSharp

theorem response_converges (rh : RiemannHypothesis) (p : ℕ) :
    ∃ z : ℂ, Tendsto (primeResponse residual p) atTop (𝓝 z) := by
  obtain ⟨B, hb⟩ := residual_bounded rh
  exact primeResponse_limit residual hb
    (moment_limit charge angle summable_charge residual (mellin_expansion rh)) p

/-- Each prime has its own arbitrarily large cutoffs. -/
def SeparatePrimeCap : Prop :=
  ∀ p : ℕ, p.Prime → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ M : ℕ in atTop, ‖primeResponse residual p M‖ ≤ ε

theorem separate_iff_localized (rh : RiemannHypothesis) :
    SeparatePrimeCap ↔ DilationCap residual 0 := by
  constructor
  · intro h
    apply (prime_iff_localized rh).mp
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hv : ∀ᶠ M : ℕ in atTop, ∀ p ∈ Finset.range (n + 1), p.Prime →
        ‖primeResponse residual p M‖ ≤ 1 / ((n : ℝ) + 1) := by
      apply (eventually_all_finset _).mpr
      intro p _
      by_cases hp : p.Prime
      · obtain ⟨z, hz⟩ := response_converges rh p
        have hlt : ‖z‖ < 1 / ((n : ℝ) + 1) := by
          by_contra! hge
          obtain ⟨M, hu, hl⟩ := ((h p hp _ (half_pos hε)).and_eventually
            (hz.norm.eventually (lt_mem_nhds ((half_lt_self hε).trans_le hge)))).exists
          exact (not_lt_of_ge hu) hl
        exact (hz.norm.eventually (ge_mem_nhds hlt)).mono fun M hM _ => hM
      · exact Eventually.of_forall fun _ hprime => (hp hprime).elim
    obtain ⟨M, hn, hm⟩ := ((eventually_ge_atTop n).and hv).exists
    exact ⟨M, hn, fun p hp hpn => hm p (Finset.mem_range.mpr (Nat.lt_succ_of_le hpn)) hp⟩
  · intro h p _ ε hε
    have ht := (zero_primeResponse (residual_zero rh ((localized_iff_simple rh).mp h)) p).norm
    rw [norm_zero] at ht
    exact (ht.eventually (ge_mem_nhds hε)).frequently

/-- The single real observable tested by the criterion. -/
def sineResponse (b : ℕ → ℝ) (p M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), b j * Real.sin (Real.log (p : ℝ) * b j)) /
    ((M + 1 : ℕ) : ℝ)

theorem sineResponse_eq (b : ℕ → ℝ) (p M : ℕ) :
    sineResponse b p M = (primeResponse b p M).im := by
  simp only [sineResponse, primeResponse, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
    Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  simp only [Complex.exp_im, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, Real.exp_zero, one_mul]

/-- Smallness on arbitrarily long prefixes at one integer frequency. -/
def smallSine (p : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, |sineResponse residual p M| ≤ ε

theorem imaginary_zero (rh : RiemannHypothesis) {p : ℕ} (h : smallSine p)
    {n : ℕ → ℕ} (hn : StrictMono n) {u : ℂ}
    (hu : Tendsto (fun k => primeResponse residual p (n k)) atTop (𝓝 u)) :
    u.im = 0 := by
  obtain ⟨z, hz⟩ := response_converges rh p
  have hm := tendsto_nhds_unique hu (hz.comp hn.tendsto_atTop)
  rw [hm]
  by_contra hz'
  have hpos := abs_pos.mpr hz'
  have ht := ((Complex.continuous_im.tendsto z).comp hz).abs
  obtain ⟨M, hs, hl⟩ := ((h _ (half_pos hpos)).and_eventually
    (ht.eventually (lt_mem_nhds (half_lt_self hpos)))).exists
  rw [sineResponse_eq] at hs
  exact (not_lt_of_ge hs) hl

/-- The sign-sensitive test only needs one real component for each prime. -/
def SineCap : Prop :=
  ∀ p : ℕ, p.Prime → smallSine p

theorem sine_iff_localized (rh : RiemannHypothesis) :
    SineCap ↔ DilationCap residual 0 := by
  constructor
  · intro h
    obtain ⟨B, hb⟩ := residual_bounded rh
    obtain ⟨μ, n, hn, hu, hv⟩ := empirical_subseq residual hb id
    have he : (∫ x, (x : ℝ) ^ 2 ∂(μ : Measure (Set.Icc (-B) B))) = 0 := by
      apply log_prime_sine
      intro p hp
      exact imaginary_zero rh (h p hp) hn (hu p)
    apply (localized_iff_simple rh).mpr
    exact energy_zero_iff.mp ((tendsto_nhds_unique
      ((energy_limit rh).comp hn.tendsto_atTop) hv).trans he)
  · intro h p hp ε hε
    apply (((separate_iff_localized rh).mpr h) p hp ε hε).mono
    intro M hM
    rw [sineResponse_eq]
    exact (Complex.abs_im_le_norm _).trans hM

/-- One prime, one component and one fixed threshold. -/
theorem fixed_sine_obstruction (rh : RiemannHypothesis)
    (ρ : NontrivialZero) (hm : zeroMult ρ.val ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ M : ℕ in atTop, ε < |sineResponse residual p M| := by
  have h : ¬SineCap := fun hc =>
    hm ((localized_iff_simple rh).mp ((sine_iff_localized rh).mp hc) ρ.val ρ.property)
  unfold SineCap smallSine at h
  obtain ⟨p, hp⟩ := not_forall.mp h
  obtain ⟨hprime, hf⟩ := Classical.not_imp.mp hp
  obtain ⟨ε, he⟩ := not_forall.mp hf
  obtain ⟨he', hn⟩ := Classical.not_imp.mp he
  exact ⟨p, hprime, ε, he', (not_frequently.mp hn).mono fun _ ht => lt_of_not_ge ht⟩

theorem sine_iff_boundary (rh : RiemannHypothesis) (b : ℝ → ℝ) :
    SineCap ↔ ∃ᶠ T : ℝ in atTop, 0 < Ncount 0 T ∧
      quadraticSelbergTilt T (b T) 0 < 1 + 2 / (Ncount 0 T : ℝ) :=
  (sine_iff_localized rh).trans (localized_iff_boundary rh b)

theorem simple_of_sine (rh : RiemannHypothesis) (hp : SineCap) :
    Simple :=
  simple_of_localized rh ((sine_iff_localized rh).mp hp)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.response_converges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_converges

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.separate_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separate_iff_localized

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.fixed_sine_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_sine_obstruction

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sine_iff_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sine_iff_boundary

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.simple_of_sine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_sine

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sineResponse_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineResponse_eq

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sine_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sine_iff_localized

end RiemannResearch.Analysis.QuadraticSelbergWindow
