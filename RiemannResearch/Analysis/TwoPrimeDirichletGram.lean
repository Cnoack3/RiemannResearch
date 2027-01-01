import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.CharacterConductorUnfolding
import RiemannResearch.Analysis.CriticalLineFamilies
import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.Analysis.OrdinateGramMatrix
import RiemannResearch.Analysis.SummableOrdinateKernel
import RiemannResearch.Analysis.TwoPrimeTrace
import RiemannResearch.Analysis.TwoPrimeTraceGram
import RiemannResearch.Analysis.TwoPrimeZetaBound
import RiemannResearch.Analysis.TwoPrimeZetaMellin
import RiemannResearch.NumberTheory.GRHProgressions.Growth
import RiemannResearch.OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.ThmE.LocalCountChi
import RiemannResearch.RH.WeilExplicitFormula.ThmE.Statement
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.ZeroSummability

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
open Zeta23 Zeta23.ThmE Zeta23.WeilEF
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

/-- Distinct strip zeros. The weights below include the analytic orders. -/
abbrev CharacterZero := {r : ℂ // IsNontrivialZeroL χ r}

def characterCoeff := coeff (fun r : CharacterZero χ => (r : ℂ))
  (fun r => zeroMultL χ (r : ℂ))

def characterWave := wave (fun r : CharacterZero χ => (r : ℂ))
  (fun r => zeroMultL χ (r : ℂ))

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

private theorem primitive_summable (hp : χ.IsPrimitive) :
    Summable (characterCoeff χ) := by
  by_cases hq : 1 < q
  · obtain ⟨A, hA, hl⟩ := localCountChi hq hp
    have hl' : ∀ t : ℝ, ((LZeros (LSeam_of hq hp)).N t (t + 1) : ℝ) ≤
        A * Real.log (|t| + 3) := by
      intro t
      rw [LZeros_N]
      exact hl t
    have hs : Summable (fun r : CharacterZero χ =>
        (zeroMultL χ r : ℝ) / (1 + Complex.normSq (gammaOf (r : ℂ)))) :=
      zero_sum_inv_sq_gen (LZeros (LSeam_of hq hp)) hA hl'
    apply (hs.mul_left 4).of_norm_bounded
    intro r
    have hg : Complex.normSq (gammaOf (r : ℂ)) = (r : ℂ).im ^ 2 := by
      rw [Complex.normSq_apply, gammaOf_re, gammaOf_im, character_line χ r]
      ring
    have hn : 0 ≤ (zeroMultL χ r : ℝ) / ((1 / 2 : ℝ) ^ 2 + (r : ℂ).im ^ 2) := by
      positivity
    rw [characterCoeff_eq, Complex.norm_of_nonneg hn, hg, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (zeroMultL χ r)) (sq_nonneg (r : ℂ).im)]
  · have he : q = 1 := by have := NeZero.ne q; omega
    subst q
    let S (L : ℂ → ℂ) := Summable (coeff
      (fun r : {z : ℂ // L z = 0 ∧ 0 < z.re ∧ z.re < 1} => (r : ℂ))
      (fun r => (analyticOrderAt L (r : ℂ)).toNat))
    change S χ.LFunction
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact paired_reciprocal_summable

/-- Absolute convergence over the entire strip, including imprimitive levels. -/
theorem characterCoeff_summable : Summable (characterCoeff χ) := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let j : CharacterZero χ → CharacterZero χ.primitiveCharacter := fun r =>
    ⟨r.val, (AllConductorPrimorial.conductor_zero χ r.property.2.1 r.property.2.2).mp
      r.property.1, r.property.2⟩
  have hj : Function.Injective j := by
    intro x y e
    have he := congrArg (fun z : CharacterZero χ.primitiveCharacter => (z : ℂ)) e
    exact Subtype.ext he
  refine ((primitive_summable χ.primitiveCharacter χ.primitiveCharacter_isPrimitive).comp_injective
    hj).congr ?_
  intro r
  have h1 : (r : ℂ) ≠ 1 := by
    intro e
    simpa [e] using r.property.2.2
  have hm := RiemannResearch.ImprimitiveEuler.zeroMultL_changeLevel
    χ.conductor_dvd_level χ.primitiveCharacter r.property.2.1 h1
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at hm
  simp only [Function.comp_apply, j, characterCoeff, coeff, hm]

theorem characterWave_summable (t : ℝ) :
    Summable (fun r : CharacterZero χ =>
      characterCoeff χ r * Complex.exp (((r : ℂ) - 1 / 2) * (t : ℂ))) :=
  summable_wave (z := fun r : CharacterZero χ => (r : ℂ)) (m := fun r => zeroMultL χ r)
    (characterCoeff_summable χ) (fun r => r.property.2) t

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

theorem characterWave_modOne (η : DirichletCharacter ℂ 1) : characterWave η = zetaWave := by
  let W (L : ℂ → ℂ) := wave
    (fun r : {z : ℂ // L z = 0 ∧ 0 < z.re ∧ z.re < 1} => (r : ℂ))
    (fun r => (analyticOrderAt L (r : ℂ)).toNat)
  change W η.LFunction = W riemannZeta
  rw [DirichletCharacter.LFunction_modOne_eq]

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

/-- The signed zeta test recovers RH through the Mellin converse.
The field theorem supplies Dirichlet GRH through cyclotomic factorization. -/
theorem tensor_two_prime :
    RiemannHypothesis ∧ Goldbach.GRH ∧
    (∀ w, 0 ≤ reciprocalConstant ^ 2 - ‖zetaWave (word w)‖ ^ 2) ∧
    (∀ (n : ℕ) [NeZero n] (η : DirichletCharacter ℂ n) (w : ℤ × ℤ),
      0 ≤ (characterWave η 0).re ^ 2 - ‖characterWave η (word w)‖ ^ 2) :=
  ⟨rh_iff_zeta_word_bound.mpr zeta_word_bound, tensor_dirichlet_grh, zeta_word_det_nonneg,
    fun _ _ η => character_word_det_nonneg η⟩

run_cmd do
  for decl in [``OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine, ``tensor_field_lines, ``tensor_dirichlet_grh,
      ``character_line, ``characterCoeff_eq, ``characterCoeff_summable,
      ``characterWave_summable, ``characterWave_uniformContinuous, ``characterWave_kernel,
      ``characterWave_zero, ``characterWave_bound, ``character_word_det_nonneg,
      ``characterWave_modOne, ``character_matrix_posSemidef, ``zeta_word_matrix_posSemidef,
      ``tensor_two_prime] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
