import RiemannResearch.RH.SparseParetoCoreCoordinates
import RiemannResearch.RH.MellinLegalPalmRegularization
import RiemannResearch.Analysis.PrimeOrdinatePhaseGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity

/-!
# Exact prime recovery from positively weighted Pareto cores

Source: user-provided sparse Pareto Mellin construction and the finite
Gram--Schmidt identity `rawSymbol_expansion`. The retained labels here are
the complete conductor prefix, with strictly positive occupations. The
inverse occupation factors cancel in a finite polynomial identity before
evaluation. No division by the zeta envelope is used, including at zeros.

These recovered prime phases are the inputs of the existing native
prime-passage construction; a probabilistic coupling is not asserted here.
-/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace RiemannResearch.RH.Pareto.CorePrimeRecovery
open MellinFrequency
open SparseMellin.ArithmeticCore
open RiemannResearch.Analysis

/-- A complete finite mode coordinate with a positive occupation weight. -/
def weightedModeSymbol (θ : ℕ → ℝ) (n : ℕ) (j : Fin n) (t : ℝ) : ℂ :=
  (Real.sqrt (θ j.val) : ℂ) * modeSymbol n j t

/-- The real inverse coefficient for a labeled raw conductor. -/
def weightedCoefficient (θ : ℕ → ℝ) (i : ℕ) (j : Fin (i + 1)) : ℝ :=
  rawCoefficient i j / Real.sqrt (θ j.val)

theorem weighted_coefficient_symbol (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (i : ℕ) (j : Fin (i + 1)) (t : ℝ) :
    (weightedCoefficient θ i j : ℂ) * weightedModeSymbol θ (i + 1) j t =
      (rawCoefficient i j : ℂ) * modeSymbol (i + 1) j t := by
  have hs : Real.sqrt (θ j.val) ≠ 0 := (Real.sqrt_pos.mpr (hθ j.val)).ne'
  unfold weightedCoefficient weightedModeSymbol
  rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hs]

/-- Reconstruction is a finite signed core polynomial at every real height. -/
def recoveredSymbol (θ : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ∑ j : Fin (i + 1),
    (weightedCoefficient θ i j : ℂ) * weightedModeSymbol θ (i + 1) j t

theorem recoveredSymbol_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j) (i : ℕ) (t : ℝ) :
    recoveredSymbol θ i t = residueSymbol i t := by
  unfold recoveredSymbol
  simp_rw [weighted_coefficient_symbol θ hθ]
  exact rawSymbol_expansion i t

/-- The positive-sign prime phase recovered without a zeta quotient. -/
def recoveredColumn (θ : ℕ → ℝ) (p : ℕ) (t : ℝ) : ℂ :=
  (Real.sqrt (p : ℝ) : ℂ) * star (1 / (p : ℂ) - recoveredSymbol θ (p - 2) t)

theorem recoveredColumn_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    {p : ℕ} (hp : p.Prime) (t : ℝ) :
    recoveredColumn θ p t = PrimeOrdinatePhaseGram.column p t := by
  rw [recoveredColumn, recoveredSymbol_eq θ hθ]
  exact (recover_prime_column hp t).symm

/-- The same real, unit-variance Haar reward used by the native prime rows. -/
def recoveredReward (θ : ℕ → ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * (recoveredColumn θ p t).re

theorem recoveredReward_eq (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    {p : ℕ} (hp : p.Prime) (t : ℝ) :
    recoveredReward θ p t = Real.sqrt 2 * Real.cos (t * Real.log p) := by
  rw [recoveredReward, recoveredColumn_eq θ hθ hp]
  change Real.sqrt 2 * (Complex.exp (((t * Real.log p : ℝ) : ℂ) * Complex.I)).re = _
  simp only [Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, one_mul,
    sub_zero, Real.exp_zero, mul_zero, mul_one, add_zero]

/-- Changing positive occupations leaves the recovered native observable exact. -/
theorem recoveredReward_independent_of_occupation (θ η : ℕ → ℝ)
    (hθ : ∀ j, 0 < θ j) (hη : ∀ j, 0 < η j) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    recoveredReward θ p t = recoveredReward η p t := by
  rw [recoveredReward_eq θ hθ hp, recoveredReward_eq η hη hp]

end RiemannResearch.RH.Pareto.CorePrimeRecovery
