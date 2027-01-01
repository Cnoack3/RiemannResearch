import RiemannResearch.Analysis.ActualZeroHorizontalEnergy
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.ZetaReflect
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed deficit of the two-prime trace

The trace, time words and convergence estimates are factored out of
TwoPrimeTraceGram for reuse with different summability proofs.
Horizontal reflection takes the coefficient to its conjugate. Averaging
at t and -t therefore keeps both the cosh and the sinh terms in the
real part. The remaining cosine loss is nonnegative on the whole strip.
-/

noncomputable section
open Zeta23
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.TwoPrimeTraceGram
open ActualZeroHorizontalEnergy

def word (w : ℤ × ℤ) : ℝ := (w.1 : ℝ) * Real.log 2 + (w.2 : ℝ) * Real.log 3

variable {ι : Type*}

def coeff (z : ι → ℂ) (m : ι → ℕ) (i : ι) : ℂ := (m i : ℂ) / (z i * (1 - z i))

def wave (z : ι → ℂ) (m : ι → ℕ) (t : ℝ) : ℂ :=
  ∑' i, coeff z m i * Complex.exp ((z i - 1 / 2) * (t : ℂ))

/-- The real part of the zero controls the magnitude exactly, with no
restriction on its ordinate or on the sign of the observation time. -/
theorem norm_wave_term (c ρ : ℂ) (t : ℝ) :
    ‖c * Complex.exp ((ρ - 1 / 2) * (t : ℂ))‖ =
      ‖c‖ * Real.exp ((ρ.re - 1 / 2) * t) := by
  rw [norm_mul, Complex.norm_exp]
  simp [Complex.mul_re]

/-- One summable majorant works throughout the interval, even off the line. -/
theorem norm_wave_term_le (c ρ : ℂ) (hρ : 0 < ρ.re ∧ ρ.re < 1)
    {R t : ℝ} (ht : |t| ≤ R) :
    ‖c * Complex.exp ((ρ - 1 / 2) * (t : ℂ))‖ ≤ ‖c‖ * Real.exp (R / 2) := by
  rw [norm_wave_term]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have h : |ρ.re - 1 / 2| ≤ 1 / 2 := abs_le.mpr (by constructor <;> linarith [hρ.1, hρ.2])
  calc
    _ ≤ |(ρ.re - 1 / 2) * t| := le_abs_self _
    _ = |ρ.re - 1 / 2| * |t| := abs_mul _ _
    _ ≤ 1 / 2 * R := mul_le_mul h ht (abs_nonneg _) (by norm_num)
    _ = _ := by ring

theorem summable_wave {z : ι → ℂ} {m : ι → ℕ} (hs : Summable (coeff z m))
    (strip : ∀ i, 0 < (z i).re ∧ (z i).re < 1) (t : ℝ) :
    Summable (fun i => coeff z m i * Complex.exp ((z i - 1 / 2) * (t : ℂ))) := by
  exact (hs.norm.mul_right (Real.exp (|t| / 2))).of_norm_bounded
    (fun i => norm_wave_term_le _ _ (strip i) le_rfl)

def zetaWave := wave (fun r : ActualZero => (r : ℂ)) (fun r => zeroMult (r : ℂ))

/-- The coefficient of each distinct strip zero, counted with analytic multiplicity. -/
def traceCoeff (r : ActualZero) : ℂ :=
  coeff (fun u : ActualZero => (u : ℂ)) (fun u => zeroMult (u : ℂ)) r

/-- The nonnegative part of the drop from time zero. -/
def cosineLoss (t : ℝ) (r : ActualZero) : ℝ :=
  (traceCoeff r).re * (1 - Real.cos ((r : ℂ).im * t))

/-- The signed residual after pairing β with 1 - β at fixed ordinate.
Both the real and imaginary parts of the coefficient matter. -/
def horizontalCorrection (t : ℝ) (r : ActualZero) : ℝ :=
  (traceCoeff r).re * (Real.cosh (((r : ℂ).re - 1 / 2) * t) - 1) *
      Real.cos ((r : ℂ).im * t) -
    (traceCoeff r).im * Real.sinh (((r : ℂ).re - 1 / 2) * t) * Real.sin ((r : ℂ).im * t)

theorem traceCoeff_re_nonneg (r : ActualZero) : 0 ≤ (traceCoeff r).re := by
  have hd : 0 ≤ ((r : ℂ) * (1 - (r : ℂ))).re := by
    have hb := mul_nonneg r.property.2.1.le (sub_nonneg.mpr r.property.2.2.le)
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub, mul_neg, sub_neg_eq_add]
    exact add_nonneg hb (mul_self_nonneg _)
  unfold traceCoeff coeff
  rw [Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) (Complex.normSq_nonneg _)

theorem cosineLoss_nonneg (t : ℝ) (r : ActualZero) : 0 ≤ cosineLoss t r :=
  mul_nonneg (traceCoeff_re_nonneg r) (sub_nonneg.mpr (Real.cos_le_one _))

theorem summable_cosineLoss (hs : Summable traceCoeff) (t : ℝ) :
    Summable (cosineLoss t) := by
  refine Summable.of_nonneg_of_le (cosineLoss_nonneg t) ?_ (hs.norm.mul_right 2)
  intro r
  exact mul_le_mul (Complex.re_le_norm _) (by linarith [Real.neg_one_le_cos ((r : ℂ).im * t)])
    (sub_nonneg.mpr (Real.cos_le_one _)) (norm_nonneg _)

private def zeroMirror : Equiv.Perm ActualZero :=
  Equiv.mk (fun r => ⟨Zeta23.reflect r, zeta_reflect_zero _ r.property⟩)
    (fun r => ⟨Zeta23.reflect r, zeta_reflect_zero _ r.property⟩)
    (by intro r; apply Subtype.ext; simp [Zeta23.reflect])
    (by intro r; apply Subtype.ext; simp [Zeta23.reflect])

/-- Reindexing by horizontal reflection preserves the real part of the trace. -/
theorem zetaWave_re_neg (t : ℝ) : (zetaWave (-t)).re = (zetaWave t).re := by
  suffices h : zetaWave (-t) = conj (zetaWave t) by rw [h, Complex.conj_re]
  unfold zetaWave wave
  rw [Complex.conj_tsum]
  refine Eq.trans ?_ (zeroMirror.tsum_eq _)
  apply tsum_congr
  intro r
  have hr : (zeroMirror r : ℂ) = Zeta23.reflect r := rfl
  simp only [coeff, hr, zeta_mult_reflect _ r.property, map_mul, map_div₀,
    map_natCast, map_sub, map_one, map_ofNat, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.ofReal_neg]
  have hc : conj (Zeta23.reflect (r : ℂ)) = 1 - (r : ℂ) := by simp [Zeta23.reflect]
  rw [hc, sub_sub_cancel, mul_comm (1 - (r : ℂ)) (r : ℂ)]
  congr 2
  ring

private def realTerm (t : ℝ) (r : ActualZero) : ℝ :=
  (traceCoeff r * Complex.exp (((r : ℂ) - 1 / 2) * (t : ℂ))).re

private theorem realTerm_sum (hs : Summable traceCoeff) (t : ℝ) :
    HasSum (realTerm t) (zetaWave t).re :=
  Complex.hasSum_re (summable_wave (z := fun r : ActualZero => (r : ℂ))
    (m := fun r => zeroMult (r : ℂ)) hs (fun r => r.property.2) t).hasSum

private theorem correction_eq (t : ℝ) (r : ActualZero) :
    horizontalCorrection t r =
      (realTerm t r + realTerm (-t) r) / 2 - realTerm 0 r + cosineLoss t r := by
  simp [horizontalCorrection, realTerm, cosineLoss, Complex.mul_re, Complex.mul_im,
    Complex.exp_re, Complex.exp_im, Real.cosh_eq, Real.sinh_eq]
  ring

/-- The signed correction is summable at each real time. The cosine loss
is summed separately so no cancellation between divergent series is used. -/
theorem horizontalCorrection_hasSum (hs : Summable traceCoeff) (t : ℝ) :
    HasSum (horizontalCorrection t)
      ((zetaWave t).re - (zetaWave 0).re + ∑' r, cosineLoss t r) := by
  have he := ((realTerm_sum hs t).add (realTerm_sum hs (-t))).div_const 2
  rw [zetaWave_re_neg, add_self_div_two] at he
  rw [show horizontalCorrection t = _ from funext (correction_eq t)]
  exact (he.sub (realTerm_sum hs 0)).add (summable_cosineLoss hs t).hasSum

theorem horizontalCorrection_zero (t : ℝ) (r : ActualZero) (h : (r : ℂ).re = 1 / 2) :
    horizontalCorrection t r = 0 := by
  simp [horizontalCorrection, h]

run_cmd do
  for decl in [``norm_wave_term, ``norm_wave_term_le, ``summable_wave, ``traceCoeff_re_nonneg,
      ``cosineLoss_nonneg, ``summable_cosineLoss, ``zetaWave_re_neg,
      ``horizontalCorrection_hasSum, ``horizontalCorrection_zero] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.TwoPrimeTraceGram
