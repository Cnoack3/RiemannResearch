/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.RamificationInertia.Ramification

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open IsDedekindDomain NumberField

/-- There are principal primes of absolute local degree one over arbitrarily large
rational primes, in any number field. (In the Galois case these rational primes
split completely.) This supplies the digit prime in the regular data in
Chapter 2. -/
def HasPrincipalPrimes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    ∃ v : HeightOneSpectrum (𝓞 K),
      v.asIdeal.IsPrincipal ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      Nat.Prime v.asIdeal.absNorm ∧ n < v.asIdeal.absNorm

end OAI.NumberTheory.ExtendedRiemannHypothesis
