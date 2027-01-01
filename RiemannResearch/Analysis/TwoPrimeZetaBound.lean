import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.TwoPrimeTraceGram
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Main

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

open ActualZeroReciprocalConstant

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

run_cmd do
  for decl in [``OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis,
      ``zetaWave_bound, ``zeta_word_bound, ``zeta_word_max, ``zeta_word_det_nonneg] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
