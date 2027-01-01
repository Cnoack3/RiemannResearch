import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.CriticalLineFamilies
import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.Analysis.OrdinateGramMatrix
import RiemannResearch.Analysis.SummableOrdinateKernel
import RiemannResearch.Analysis.TwoPrimeTrace
import RiemannResearch.Analysis.TwoPrimeDirichletMellin
import RiemannResearch.Analysis.TwoPrimeTraceGram
import RiemannResearch.Analysis.TwoPrimeZetaBound
import RiemannResearch.Analysis.TwoPrimeZetaMellin
import RiemannResearch.NumberTheory.GRHProgressions.Growth
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.ThmE.Statement

/-!
# The full Dirichlet two-prime trace from the tensor comparison

Source for the number-field theorem and its proof: OpenAI,
[The extended Riemann hypothesis for Dedekind zeta functions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean).
The port in RiemannResearch.OAI supplies the theorem directly. We use the
cyclotomic adapter for Dirichlet GRH at all levels. The actual rows in the
Hilbert–Pólya test contain both signs, any central zero, and analytic orders.
Unit-window counting gives the summable majorant on primitive rows. Changing
level preserves the strip zeros and their orders.
-/

noncomputable section
open Zeta23 Zeta23.ThmE
open scoped ComplexOrder

namespace RiemannResearch.Analysis.TwoPrimeTraceGram
open ArithmeticKPZ ActualZeroReciprocalConstant
open RiemannResearch.NumberTheory.GRHProgressions
open OrdinateSpectralKernel

/-- Every continuation in the project's number-field formulation. -/
theorem tensor_field_lines : FieldLines :=
  AllConductorPrimorial.fieldLines_of_dedekind
    (AllConductorPrimorial.continued_of_openAI
      OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine)

/-- Includes principal and imprimitive characters at every positive modulus. -/
theorem tensor_dirichlet_grh : Goldbach.GRH :=
  AllConductorPrimorial.of_openAI_erh tensor_field_lines

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

theorem character_line (r : CharacterZero χ) : (r : ℂ).re = 1 / 2 :=
  tensor_dirichlet_grh q χ r r.property.2.1 r.property.2.2 r.property.1

theorem characterCoeff_eq (r : CharacterZero χ) :
    characterCoeff χ r =
      (((zeroMultL χ r : ℝ) / ((1 / 2 : ℝ) ^ 2 + (r : ℂ).im ^ 2) : ℝ) : ℂ) := by
  have h := character_line χ r
  have den : (r : ℂ) * (1 - (r : ℂ)) =
      ((((1 / 2 : ℝ) ^ 2 + (r : ℂ).im ^ 2) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      simp [Complex.mul_re, h]
      ring
    · rw [Complex.ofReal_im]
      simp [Complex.mul_im, h]
      ring
  simp only [characterCoeff, coeff, den, Complex.ofReal_div, Complex.ofReal_natCast]

theorem characterWave_uniformContinuous : UniformContinuous (characterWave χ) :=
  uniformContinuous_wave_on_line (z := fun r : CharacterZero χ => (r : ℂ))
    (m := fun r => zeroMultL χ r) (characterCoeff_summable χ) (character_line χ)

theorem characterWave_kernel (t : ℝ) :
    characterWave χ t = infiniteKernel (fun r => ‖characterCoeff χ r‖)
      (fun r => (r : ℂ).im) t :=
  wave_on_line (fun r : CharacterZero χ => zeroMultL χ r) (character_line χ) t

theorem characterWave_zero :
    characterWave χ 0 = ((∑' r, ‖characterCoeff χ r‖ : ℝ) : ℂ) := by
  rw [characterWave_kernel, infiniteKernel_zero _ _ (characterCoeff_summable χ).norm]

theorem characterWave_bound (t : ℝ) :
    ‖characterWave χ t‖ ≤ (characterWave χ 0).re :=
  mass_bound (z := fun r : CharacterZero χ => (r : ℂ)) (m := fun r => zeroMultL χ r)
    (characterCoeff_summable χ) (character_line χ) t

theorem character_word_det_nonneg (w : ℤ × ℤ) :
    0 ≤ (characterWave χ 0).re ^ 2 - ‖characterWave χ (word w)‖ ^ 2 :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (characterWave_bound χ (word w)) 2)

section FiniteTests
variable {ι : Type*}

/-- Full character Gram at any finite family of real times. -/
theorem character_matrix_posSemidef [Finite ι] (time : ι → ℝ) :
    Matrix.PosSemidef (Matrix.of fun i j => characterWave χ (time i - time j)) := by
  simp only [characterWave_kernel]
  exact infinite_matrix_posSemidef _ _ (characterCoeff_summable χ).norm
    (fun _ => norm_nonneg _) time

theorem zeta_word_matrix_posSemidef [Finite ι] (w : ι → ℤ × ℤ) :
    Matrix.PosSemidef (Matrix.of fun i j => zetaWave (word (w i) - word (w j))) := by
  rw [← characterWave_modOne (1 : DirichletCharacter ℂ 1)]
  exact character_matrix_posSemidef _ (word ∘ w)

end FiniteTests

/-- Both Mellin converses applied to the tensor-derived trace bounds.
The field theorem already supplies the line inputs for the forward bounds. -/
theorem tensor_two_prime :
    RiemannHypothesis ∧ Goldbach.GRH ∧
    (∀ w, 0 ≤ reciprocalConstant ^ 2 - ‖zetaWave (word w)‖ ^ 2) ∧
    (∀ (n : ℕ) [NeZero n] (η : DirichletCharacter ℂ n) (w : ℤ × ℤ),
      0 ≤ (characterWave η 0).re ^ 2 - ‖characterWave η (word w)‖ ^ 2) := by
  have det : ∀ (n : ℕ) [NeZero n] (η : DirichletCharacter ℂ n) (w : ℤ × ℤ),
      0 ≤ (characterWave η 0).re ^ 2 - ‖characterWave η (word w)‖ ^ 2 :=
    fun _ _ η => character_word_det_nonneg η
  exact ⟨rh_iff_zeta_word_bound.mpr zeta_word_bound, grh_iff_character_word_det.mpr det,
    zeta_word_det_nonneg, det⟩

run_cmd do
  for decl in [``OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine, ``tensor_field_lines, ``tensor_dirichlet_grh,
      ``character_line, ``characterCoeff_eq, ``characterWave_uniformContinuous,
      ``characterWave_kernel, ``characterWave_zero, ``characterWave_bound,
      ``character_word_det_nonneg, ``character_matrix_posSemidef, ``zeta_word_matrix_posSemidef,
      ``tensor_two_prime] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
