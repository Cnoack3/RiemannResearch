import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Closure
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed
import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.TwoPrimeTrace
import RiemannResearch.Analysis.TwoPrimeTraceGram
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed

/-!
# The sharp two-prime bound for the zeta trace

The arithmetic input is proved in the imported Lean modules. See
[OpenAI math](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
and the port notes in `RiemannResearch/OAI/README.md`. The finite comparison
gives the Dedekind critical line theorem. Its rational specialization makes
the paired zero coefficients nonnegative, with total mass fixed by `zeta_zero`.
The empty word attains this mass.
-/

namespace RiemannResearch.Analysis.TwoPrimeTraceGram

open ActualZeroReciprocalConstant ActualZeroHorizontalEnergy
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- The trace bound at every real time, counting analytic multiplicities. -/
theorem zetaWave_bound (t : ℝ) : ‖zetaWave t‖ ≤ reciprocalConstant :=
  zeta_bound OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis t

/-- The sharp bound on all signed words in log 2 and log 3. -/
theorem zeta_word_bound (w : ℤ × ℤ) : ‖zetaWave (word w)‖ ≤ reciprocalConstant :=
  zetaWave_bound (word w)

/-- Equality at the empty word makes the bound optimal. -/
theorem zeta_word_max :
    IsGreatest (Set.range fun w => ‖zetaWave (word w)‖) reciprocalConstant := by
  constructor
  · refine ⟨(0, 0), ?_⟩
    have h : 0 ≤ reciprocalConstant := (norm_nonneg _).trans (zetaWave_bound 0)
    simp [word, zeta_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]
  · rintro _ ⟨w, rfl⟩
    exact zeta_word_bound w

/-- Nonnegativity of each two-point Gram determinant. -/
theorem zeta_word_det_nonneg (w : ℤ × ℤ) :
    0 ≤ reciprocalConstant ^ 2 - ‖zetaWave (word w)‖ ^ 2 :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (zeta_word_bound w) 2)

/-- Specialize the proved Dedekind comparison to each individual strip zero.
The pole-clearing factor is nonzero there, so horizontal reflection leaves
no correction to the cosine loss. -/
theorem correction_vanishes (t : ℝ) (r : ActualZero) :
    horizontalCorrection t r = 0 := by
  apply horizontalCorrection_zero
  obtain ⟨g, hg, hg1, hgeq, hgz⟩ := dedekindZeta_criticalLine ℚ
  have hc : IsContinuation ℚ g := ⟨hg, hg1, hgeq⟩
  have hr : Zeta23.IsNontrivialZero (r : ℂ) := r.property
  have hne : (r : ℂ) ≠ 1 := by
    intro he
    have hlt := hr.2.2
    rw [he, Complex.one_re] at hlt
    exact lt_irrefl _ hlt
  apply hgz (r : ℂ) hr.2.1 hr.2.2
  rw [← meromorphicZeta_zero_iff hne, hc.meromorphicZeta_eq_riemannZeta hne, hr.1]

/-- Exact deficit at every real time, with analytic multiplicities. -/
theorem zetaWave_cosine_gap (t : ℝ) :
    reciprocalConstant - (zetaWave t).re = ∑' r, cosineLoss t r := by
  have h := zetaWave_deficit t
  rw [zeta_zero, Complex.ofReal_re, funext (correction_vanishes t), tsum_zero, sub_zero] at h
  exact h

/-- Restricting to strictly positive words removes the empty word but does
not decrease the least possible upper bound. -/
theorem zeta_word_upper_sharp :
    IsLeast {B : ℝ | ∀ w, 0 < word w → (zetaWave (word w)).re ≤ B} reciprocalConstant := by
  constructor
  · intro w _
    rw [← sub_nonneg, zetaWave_cosine_gap]
    exact tsum_nonneg (cosineLoss_nonneg _)
  · intro B hb
    by_contra! hsmall
    have hopen : IsOpen {s : ℝ | B < (zetaWave s).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp continuous_zetaWave)
    have h0 : B < (zetaWave 0).re := by rwa [zeta_zero, Complex.ofReal_re]
    have hnear : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
    have hn := mem_closure_iff.mp hnear _ hopen h0
    obtain ⟨_, ⟨hs, hp⟩, w, rfl⟩ := dense_words.inter_open_nonempty _ (hopen.inter isOpen_Ioi) hn
    exact (hb w hp).not_gt hs

/-- The upper-bound side of the positive-word criterion, with no premises. -/
theorem zeta_word_upper :
    ∃ B : ℝ, ∀ w, 0 < word w → (zetaWave (word w)).re ≤ B :=
  ⟨reciprocalConstant, zeta_word_upper_sharp.1⟩

run_cmd do
  for decl in [``OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis,
      ``zetaWave_bound, ``zeta_word_bound, ``zeta_word_max, ``zeta_word_det_nonneg,
      ``correction_vanishes, ``zetaWave_cosine_gap, ``zeta_word_upper_sharp, ``zeta_word_upper] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
