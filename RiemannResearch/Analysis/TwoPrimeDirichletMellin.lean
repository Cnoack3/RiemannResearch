import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.CharacterConductorUnfolding
import RiemannResearch.Analysis.CriticalLineFamilies
import RiemannResearch.Analysis.OpenAIConductors
import RiemannResearch.Analysis.TwoPrimeTrace
import RiemannResearch.Analysis.TwoPrimeTraceGram
import RiemannResearch.Analysis.TwoPrimeMellinSpectrum
import RiemannResearch.NumberTheory.GRHProgressions.Growth
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.ThmE.LocalCountChi
import RiemannResearch.RH.WeilExplicitFormula.ThmE.SeamL
import RiemannResearch.RH.WeilExplicitFormula.ThmE.Statement
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.ZeroSummability

/-!
# A two-prime Mellin criterion for every Dirichlet character

The proof uses the unit-window count for primitive L-functions, the finite
Euler factors and the common Mellin argument for a reflected strip spectrum.
No critical-line theorem enters the summability or converse proofs.
The question and the signed observation times come from the Hilbert–Pólya
section of the research site. The tail comparison follows the finite-window
argument of Zeta23.WeilEF.EF_zero_sum_summable_gen.
-/

noncomputable section
open Filter Zeta23 Zeta23.ThmE Zeta23.WeilEF
namespace RiemannResearch.Analysis.TwoPrimeTraceGram
open ArithmeticKPZ ActualZeroReciprocalConstant
open RiemannResearch.NumberTheory.GRHProgressions

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Distinct strip zeros. The weights below include the analytic orders. -/
abbrev CharacterZero := {r : ℂ // IsNontrivialZeroL χ r}

def characterCoeff := coeff (fun r : CharacterZero χ => (r : ℂ))
  (fun r => zeroMultL χ (r : ℂ))

def characterWave := wave (fun r : CharacterZero χ => (r : ℂ))
  (fun r => zeroMultL χ (r : ℂ))

private theorem primitive_seam (hp : χ.IsPrimitive) : LSeam χ := by
  by_cases hq : 1 < q
  · exact LSeam_of hq hp
  have he : q = 1 := by have := NeZero.ne q; omega
  subst q
  constructor
  · simpa only [IsNontrivialZeroL, zeroMultL, DirichletCharacter.LFunction_modOne_eq,
      IsNontrivialZero, zeroMult] using zetaSeam.one_le_mult
  · simpa only [IsNontrivialZeroL, DirichletCharacter.LFunction_modOne_eq,
      IsNontrivialZero] using zetaSeam.reflect_zero
  · simpa only [IsNontrivialZeroL, zeroMultL, DirichletCharacter.LFunction_modOne_eq,
      IsNontrivialZero, zeroMult] using zetaSeam.mult_reflect
  · simpa only [IsNontrivialZeroL, DirichletCharacter.LFunction_modOne_eq,
      IsNontrivialZero] using zetaSeam.finite_window

private theorem conductor_order (r : ℂ) (hr : IsNontrivialZeroL χ r) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    zeroMultL χ r = zeroMultL χ.primitiveCharacter r := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 : r ≠ 1 := by
    intro e
    simpa [e] using hr.2.2
  have h := RiemannResearch.ImprimitiveEuler.zeroMultL_changeLevel
    χ.conductor_dvd_level χ.primitiveCharacter hr.2.1 h1
  rwa [DirichletCharacter.changeLevel_primitiveCharacter] at h

private theorem full_seam : LSeam χ := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs := primitive_seam χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have he (r : ℂ) : IsNontrivialZeroL χ r ↔ IsNontrivialZeroL χ.primitiveCharacter r := by
    constructor
    · exact fun h => ⟨(AllConductorPrimorial.conductor_zero χ h.2.1 h.2.2).mp h.1, h.2⟩
    · exact fun h => ⟨(AllConductorPrimorial.conductor_zero χ h.2.1 h.2.2).mpr h.1, h.2⟩
  have hr (r : ℂ) (h : IsNontrivialZeroL χ r) : IsNontrivialZeroL χ (Zeta23.reflect r) :=
    (he _).mpr (hs.reflect_zero r ((he r).mp h))
  refine ⟨?_, hr, ?_, ?_⟩
  · intro r h
    rw [conductor_order χ r h]
    exact hs.one_le_mult r ((he r).mp h)
  · intro r h
    rw [conductor_order χ _ (hr r h), conductor_order χ r h]
    exact hs.mult_reflect r ((he r).mp h)
  · intro a b
    exact (hs.finite_window a b).subset (fun r h => ⟨(he r).mp h.1, h.2⟩)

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
    refine Summable.of_norm_bounded_eventually (hs.mul_left 3) ?_
    have hf : ((fun r : CharacterZero χ => (r : ℂ)) ⁻¹' (zerosInL χ (-1) 1)).Finite :=
      ((LSeam_of hq hp).finite_window (-1) 1).preimage Subtype.val_injective.injOn
    filter_upwards [hf.compl_mem_cofinite] with r hr
    have him : 1 ≤ |(r : ℂ).im| := by
      by_contra h
      have ht := abs_lt.mp (lt_of_not_ge h)
      exact hr ⟨r.property, ht.1, ht.2.le⟩
    have hy : 1 ≤ (r : ℂ).im ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one him 2
    have hb : 0 ≤ (r : ℂ).re * (1 - (r : ℂ).re) :=
      mul_nonneg r.property.2.1.le (sub_nonneg.mpr r.property.2.2.le)
    have hd : (r : ℂ).im ^ 2 ≤ ‖(r : ℂ) * (1 - (r : ℂ))‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      linarith
    have hpos : 0 < ‖(r : ℂ) * (1 - (r : ℂ))‖ := lt_of_lt_of_le zero_lt_one (hy.trans hd)
    have hden : 1 + Complex.normSq (gammaOf (r : ℂ)) ≤
        3 * ‖(r : ℂ) * (1 - (r : ℂ))‖ := by
      rw [Complex.normSq_apply, gammaOf_re, gammaOf_im]
      nlinarith
    have hn := Complex.normSq_nonneg (gammaOf (r : ℂ))
    simp only [characterCoeff, coeff, norm_div, Complex.norm_natCast]
    rw [← mul_div_assoc, div_le_div_iff₀ hpos (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (α := ℝ) (zeroMultL χ r))]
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
  have hm := conductor_order χ r r.property
  simp only [Function.comp_apply, j, characterCoeff, coeff, hm]

theorem characterWave_summable (t : ℝ) :
    Summable (fun r : CharacterZero χ =>
      characterCoeff χ r * Complex.exp (((r : ℂ) - 1 / 2) * (t : ℂ))) :=
  summable_wave (z := fun r : CharacterZero χ => (r : ℂ)) (m := fun r => zeroMultL χ r)
    (characterCoeff_summable χ) (fun r => r.property.2) t

theorem characterWave_modOne (η : DirichletCharacter ℂ 1) : characterWave η = zetaWave := by
  let W (L : ℂ → ℂ) := wave
    (fun r : {z : ℂ // L z = 0 ∧ 0 < z.re ∧ z.re < 1} => (r : ℂ))
    (fun r => (analyticOrderAt L (r : ℂ)).toNat)
  change W η.LFunction = W riemannZeta
  rw [DirichletCharacter.LFunction_modOne_eq]

/-- Completed analytic data for one character. This includes imprimitive levels. -/
def characterSpectrum : MellinSpectrum where
  toZeroConfig := LZeros (full_seam χ)
  interior := fun r => r.property.2
  summable := characterCoeff_summable χ

/-- The word bound need only be finite. It may depend on the character. -/
theorem stripLine_iff_word_bounded :
    StripLine χ.LFunction ↔ ∃ B : ℝ, ∀ w, ‖characterWave χ (word w)‖ ≤ B := by
  constructor
  · intro hl
    refine ⟨(characterWave χ 0).re, fun w => ?_⟩
    exact mass_bound (z := fun r : CharacterZero χ => (r : ℂ)) (m := fun r => zeroMultL χ r)
      (characterCoeff_summable χ) (fun r => hl r r.property.2.1 r.property.2.2 r.property.1)
      (word w)
  · rintro ⟨B, hb⟩ s h0 h1 hz
    exact (characterSpectrum χ).line_of_word_bound (B := B) hb ⟨s, hz, h0, h1⟩

/-- Equivalence with the actual two-point determinant, with no line input. -/
theorem stripLine_iff_word_det :
    StripLine χ.LFunction ↔ ∀ w, 0 ≤ (characterWave χ 0).re ^ 2 -
      ‖characterWave χ (word w)‖ ^ 2 := by
  constructor
  · intro hl w
    have h : ‖characterWave χ (word w)‖ ≤ (characterWave χ 0).re :=
      mass_bound (z := fun r : CharacterZero χ => (r : ℂ)) (m := fun r => zeroMultL χ r)
        (characterCoeff_summable χ) (fun r => hl r r.property.2.1 r.property.2.2 r.property.1)
        (word w)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)
  · intro h
    apply (stripLine_iff_word_bounded χ).mpr
    refine ⟨|(characterWave χ 0).re|, fun w => ?_⟩
    exact le_of_sq_le_sq (by rw [sq_abs]; exact sub_nonneg.mp (h w)) (abs_nonneg _)

/-- Uniformity in conductor is unnecessary. It suffices to test primitive characters. -/
theorem grh_iff_primitive_word_bounded :
    Goldbach.GRH ↔ ∀ (n : ℕ) [NeZero n] (η : DirichletCharacter ℂ n),
      η.IsPrimitive → ∃ B : ℝ, ∀ w, ‖characterWave η (word w)‖ ≤ B := by
  refine ⟨fun h n _ η _ => (stripLine_iff_word_bounded η).mp (h n η), fun h => ?_⟩
  exact AllConductorPrimorial.all_of_primitive
    (fun n _ η hp => (stripLine_iff_word_bounded η).mpr (h n η hp))

theorem grh_iff_character_word_det :
    Goldbach.GRH ↔ ∀ (n : ℕ) [NeZero n] (η : DirichletCharacter ℂ n) (w : ℤ × ℤ),
      0 ≤ (characterWave η 0).re ^ 2 - ‖characterWave η (word w)‖ ^ 2 :=
  ⟨fun h n _ η => (stripLine_iff_word_det η).mp (h n η),
   fun h n _ η => (stripLine_iff_word_det η).mpr (h n η)⟩

run_cmd do
  for decl in [``characterCoeff_summable, ``characterWave_summable, ``characterWave_modOne,
      ``stripLine_iff_word_bounded, ``stripLine_iff_word_det, ``grh_iff_primitive_word_bounded,
      ``grh_iff_character_word_det] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
