/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

set_option autoImplicit false

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

/-- Every number field has an entire pole-removed Dedekind zeta function,
nonzero at one, with all strip zeros on the critical line. -/
theorem dedekindZeta_criticalLine :
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) :=
  critical_line_of_comparison Primes.primeTarget hasDigitPrimes arithmeticBound gainLowerBound

/-- The rational case implies the Riemann hypothesis in Mathlib's formulation. -/
theorem riemannHypothesis : _root_.RiemannHypothesis :=
  CriticalLine.riemannHypothesis dedekindZeta_criticalLine

end OAI.NumberTheory.ExtendedRiemannHypothesis
