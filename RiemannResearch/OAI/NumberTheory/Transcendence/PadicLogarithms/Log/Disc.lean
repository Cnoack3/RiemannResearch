/-
Adapted from OpenAI math (Apache-2.0) for Lean 4.33 and RiemannResearch.
Source and changes in RiemannResearch/OAI/README.md.
-/
module
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-! The radius of convergence of the p-adic exponential. -/

@[expose] public section

/-- `p ^ (-1/(p-1))`. -/
noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

/-- The radius describes the convergence disc of the exponential. -/
def OAI.NumberTheory.Transcendence.PadicLogarithms.ExpRadiusCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℂ_[p]),
    HasSum (fun n : ℕ => x^n / (n.factorial : ℂ_[p])) (NormedSpace.exp x) ↔
    ‖x‖ < PadicComplex.expRadius p
