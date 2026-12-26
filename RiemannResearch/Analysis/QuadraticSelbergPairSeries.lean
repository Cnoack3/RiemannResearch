/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergSampling
import RiemannResearch.Analysis.QuadraticSelbergPairIntegral
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Sine-weighted prime samples as imaginary translates

Take the logarithmic Dirichlet series term by term at opposite imaginary
translates. Its antisymmetric part is the sine factor with its correct sign.
The interchange with the compact signal measure uses absolute convergence
on the original half-plane before any continuation.
-/

noncomputable section
open Filter MeasureTheory ArithmeticFunction
open scoped ComplexConjugate
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

variable {B : ℝ}
local notation "K" => Set.Icc (-B) B

/-- The imaginary component of the weighted Fourier transform. -/
def sineSignal (μ : Measure K) (t : ℝ) : ℝ :=
  (∫ x, ((x : ℝ) : ℂ) * Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I) ∂μ).im

private def sampleWave (t x : ℝ) : ℂ :=
  (x : ℂ) * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)

private theorem sampleWave_bound (t x : ℝ) : ‖sampleWave t x‖ = |x| := by
  rw [sampleWave, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one]

theorem sineSignal_bound (μ : Measure K) [IsFiniteMeasure μ] (t : ℝ) :
    |sineSignal μ t| ≤ ∫ x, |(x : ℝ)| ∂μ := by
  change |(∫ x : K, sampleWave t x ∂μ).im| ≤ _
  apply (Complex.abs_im_le_norm _).trans
  simpa only [sampleWave_bound] using
    (norm_integral_le_integral_norm (μ := μ) (fun x : K => sampleWave t x))

private def sampleTerm (n : ℕ) (z : ℂ) : ℂ := (vonMangoldt n : ℂ) / (n : ℂ) ^ (1 + z)

private theorem sampleTerm_pair (n : ℕ) (z : ℂ) (x : ℝ) :
    sampleTerm n z * ((sampleWave (Real.log n) x).im : ℂ) =
      sinePair (sampleTerm n) z x := by
  by_cases hn : n = 0
  · subst n
    simp [sampleTerm, sinePair]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have he : (n : ℂ) ^ ((x : ℂ) * Complex.I) =
      Complex.exp ((Real.log n : ℂ) * (x : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hn', Complex.ofReal_log (Nat.cast_nonneg n),
      Complex.ofReal_natCast, mul_assoc]
  have hc : conj (sampleWave (Real.log n) x) =
      (x : ℂ) * (Complex.exp ((Real.log n : ℂ) * (x : ℂ) * Complex.I))⁻¹ := by
    unfold sampleWave
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
  rw [Complex.im_eq_sub_conj, hc, sinePair, sampleTerm, sampleTerm, sampleTerm, ← add_sub_assoc,
    ← add_assoc, Complex.cpow_sub _ _ hn',
    Complex.cpow_add (1 + z) ((x : ℂ) * Complex.I) hn', he]
  unfold sampleWave
  simp only [div_eq_mul_inv, inv_inv, mul_inv]
  ring

/-- The exact series identity on the unshifted region of absolute convergence. -/
theorem pair_series (μ : Measure K) [IsFiniteMeasure μ] {h : ℂ → ℂ}
    (hs : ∀ z : ℂ, 0 < z.re → HasSum (fun n : ℕ =>
      (vonMangoldt n : ℂ) / (n : ℂ) ^ (1 + z)) (h z))
    (z : ℂ) (hz : 0 < z.re) :
    sampleDirichlet (sineSignal μ) z = pairIntegral μ h z := by
  let F (n : ℕ) (x : K) := sampleTerm n z * ((sampleWave (Real.log n) x).im : ℂ)
  have hc (t : ℝ) : Continuous (fun x : K => sampleWave t x) := by
    unfold sampleWave
    fun_prop
  have hi (t : ℝ) : Integrable (fun x : K => sampleWave t x) μ :=
    integrableOn_univ.mp ((hc t).continuousOn.integrableOn_compact isCompact_univ)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    apply Continuous.aestronglyMeasurable
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp (hc _)))
  have hbound (n : ℕ) (x : K) : ‖F n x‖ ≤ ‖sampleTerm n z‖ * |(x : ℝ)| := by
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_im_le_norm _).trans_eq (sampleWave_bound _ _)) (norm_nonneg _)
  have ht : Summable (fun n => ‖sampleTerm n z‖) := (hs z hz).summable.norm
  have hib : Integrable (fun x : K => ∑' n, ‖sampleTerm n z‖ * |(x : ℝ)|) μ := by
    simp_rw [tsum_mul_right]
    exact integrableOn_univ.mp
      ((continuous_const.mul continuous_subtype_val.abs).continuousOn.integrableOn_compact
        isCompact_univ)
  have hsum (x : K) : HasSum (fun n => F n x) (sinePair h z x) := by
    simp only [F, sampleTerm_pair]
    have h₁ := hs (z - (x : ℝ) * Complex.I) (by simpa using hz)
    have h₂ := hs (z + (x : ℝ) * Complex.I) (by simpa using hz)
    exact ((h₁.sub h₂).mul_left ((x : ℝ) : ℂ)).div_const (2 * Complex.I)
  have hint := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun x : K => sinePair h z x) (fun n x => ‖sampleTerm n z‖ * |(x : ℝ)|)
    hm (fun n => Eventually.of_forall (hbound n))
    (Eventually.of_forall fun x => ht.mul_right |(x : ℝ)|)
    hib (Eventually.of_forall hsum)
  rw [pairIntegral, ← hint.tsum_eq, sampleDirichlet_eq]
  apply tsum_congr
  intro n
  unfold F
  rw [integral_const_mul, integral_complex_ofReal]
  have him : (∫ x : K, (sampleWave (Real.log n) x).im ∂μ) = sineSignal μ (Real.log n) :=
    integral_im (hi (Real.log n))
  rw [him, sampleTerm]
  ring

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.sineSignal_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineSignal_bound

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.pair_series' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_series

end RiemannResearch.Analysis.QuadraticSelbergWindow
