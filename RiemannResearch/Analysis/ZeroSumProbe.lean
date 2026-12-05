/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.Main
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The sharp prime probe in the explicit formula for actual zeta zeros

A compact smooth test interpolates the sharp cutoff at every integer on the
exponential scale. Its upper transition is between N and N+1, so the arithmetic
sum is unchanged even at a prime power endpoint. We use the repository's
unconditional Guinand–Weil formula with analytic multiplicities and the entire
complex zero. The energy identity squares the resulting amplitude after its
absolutely convergent sum has been evaluated. No interchange with the outer
window integral or uniform bound on a zero tail is needed.
-/

noncomputable section
open Set MeasureTheory Zeta23
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace

/-- At positive logarithms of integers the weight is exactly the indicator
of 2 through N. It vanishes at nonpositive arguments. -/
def mangoldtLogWindow (N : ℕ) (v : ℝ) : ℝ :=
  Real.smoothTransition (((N : ℝ)+1) * (Real.exp v - 1)) *
    Real.smoothTransition ((N : ℝ) + 1 - Real.exp v)

theorem mangoldtLogWindow_contDiff (N : ℕ) : ContDiff ℝ 2 (mangoldtLogWindow N) := by
  have h : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  exact (h.comp (show ContDiff ℝ 2 (fun v : ℝ => ((N : ℝ)+1) * (Real.exp v - 1)) by fun_prop)).mul
    (h.comp (show ContDiff ℝ 2 (fun v : ℝ => (N : ℝ) + 1 - Real.exp v) by fun_prop))

theorem mangoldtLogWindow_of_nonpos (N : ℕ) {v : ℝ} (hv : v ≤ 0) :
    mangoldtLogWindow N v = 0 := by
  have h : ((N : ℝ)+1) * (Real.exp v - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hv))
  rw [mangoldtLogWindow, Real.smoothTransition.zero_of_nonpos h, zero_mul]

theorem mangoldtLogWindow_of_large (N : ℕ) {v : ℝ} (hv : (N : ℝ)+1 ≤ Real.exp v) :
    mangoldtLogWindow N v = 0 := by
  rw [mangoldtLogWindow, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hv), mul_zero]

theorem mangoldtLogWindow_log_nat {N n : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) :
    mangoldtLogWindow N (Real.log n) = 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 1 ≤ ((N : ℝ)+1) * ((n : ℝ) - 1) := by
    exact (show 1 ≤ (n : ℝ)-1 by linarith).trans
      (le_mul_of_one_le_left (by linarith) (by linarith))
  have h₂ : 1 ≤ (N : ℝ) + 1 - n := by linarith
  rw [mangoldtLogWindow, Real.exp_log (by linarith : (0 : ℝ) < n),
    Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂, mul_one]

/-- Test for a weighted, sharply truncated Mangoldt sum in the explicit formula. -/
def mangoldtWeilTest (N : ℕ) (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  (mangoldtLogWindow N v : ℂ) * (Real.exp (-(v/2)) : ℂ) * f v

theorem mangoldtWeilTest_contDiff (N : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (mangoldtWeilTest N f) := by
  have hc : ContDiff ℝ 2 Complex.ofRealCLM := Complex.ofRealCLM.contDiff
  have he : ContDiff ℝ 2 (fun v : ℝ => Real.exp (-(v/2))) := by fun_prop
  exact ((hc.comp (mangoldtLogWindow_contDiff N)).mul (hc.comp he)).mul hf

theorem mangoldtWeilTest_compact (N : ℕ) (f : ℝ → ℂ) :
    HasCompactSupport (mangoldtWeilTest N f) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (K := Icc 0 (Real.log ((N : ℝ)+1))) isCompact_Icc
  intro v hv
  have hw : mangoldtLogWindow N v ≠ 0 := by
    intro h
    exact (Function.mem_support.mp hv) (by simp [mangoldtWeilTest, h])
  constructor
  · exact le_of_not_gt (fun h => hw (mangoldtLogWindow_of_nonpos N h.le))
  · by_contra! h
    have he := Real.exp_le_exp.mpr h.le
    rw [Real.exp_log (by positivity : 0 < (N : ℝ)+1)] at he
    exact hw (mangoldtLogWindow_of_large N he)

theorem mangoldtWeilTest_prime_sum (N : ℕ) (f : ℝ → ℂ) :
    (∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) *
      (mangoldtWeilTest N f (Real.log n) + mangoldtWeilTest N f (-Real.log n))) =
    ∑ n ∈ Finset.Ioc 0 N, ((Λ n / (n : ℝ) : ℝ) : ℂ) * f (Real.log n) := by
  have hneg (n : ℕ) (hn : 0 < n) : mangoldtWeilTest N f (-Real.log n) = 0 := by
    have h : -Real.log n ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by exact_mod_cast hn))
    simp [mangoldtWeilTest, mangoldtLogWindow_of_nonpos N h]
  rw [tsum_eq_sum (s := Finset.Ioc 0 N)]
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hn
    by_cases hn1 : n = 1
    · simp [hn1]
    have hn2 : 2 ≤ n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have he : Real.exp (-(Real.log n / 2)) = (Real.sqrt n)⁻¹ := by
      rw [Real.exp_neg, Real.exp_half, Real.exp_log hnR]
    have hc : (Λ n / Real.sqrt n : ℝ) * (Real.sqrt n)⁻¹ = Λ n / (n : ℝ) := by
      rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt hnR.le]
    rw [hneg n hn0, add_zero, mangoldtWeilTest, mangoldtLogWindow_log_nat hn2 hnN,
      Complex.ofReal_one, one_mul, he, ← mul_assoc, ← Complex.ofReal_mul, hc]
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hN : N + 1 ≤ n := by simp only [Finset.mem_Ioc] at hn; omega
    have he : (N : ℝ)+1 ≤ Real.exp (Real.log n) := by
      rw [Real.exp_log (by exact_mod_cast hnpos : (0 : ℝ) < n)]
      exact_mod_cast hN
    rw [hneg n hnpos, add_zero, mangoldtWeilTest, mangoldtLogWindow_of_large N he]
    simp

/-- The exponent includes the full complex argument s. -/
def mangoldtMellin (N : ℕ) (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ v : ℝ, (mangoldtLogWindow N v : ℂ) * f v * Complex.exp ((s-1)*(v : ℂ))

theorem paperFT_mangoldtWeilTest (N : ℕ) (f : ℝ → ℂ) (z : ℂ) :
    paperFT (mangoldtWeilTest N f) z = mangoldtMellin N f (1/2 + Complex.I*z) := by
  unfold paperFT mangoldtWeilTest mangoldtMellin
  congr 1
  funext v
  have h : (1/2 + Complex.I*z - 1) * (v : ℂ) =
      ((-(v/2) : ℝ) : ℂ) + Complex.I*z*v := by push_cast; ring
  rw [h, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem paperFT_mangoldtWeilTest_gammaOf (N : ℕ) (f : ℝ → ℂ) (ρ : ℂ) :
    paperFT (mangoldtWeilTest N f) (gammaOf ρ) = mangoldtMellin N f ρ := by
  have h : 1/2 + Complex.I * gammaOf ρ = ρ := by
    unfold gammaOf
    field_simp <;> ring
  rw [paperFT_mangoldtWeilTest, h]

/-- A zero contributes its analytic multiplicity times its Mellin transform. -/
def mangoldtZeroTerm (N : ℕ) (f : ℝ → ℂ) (ρ : zetaZeroConfig.carrier) : ℂ :=
  (zetaZeroConfig.mult ρ : ℂ) * mangoldtMellin N f ρ

/-- Both pole contributions and the archimedean integral. -/
def mangoldtPoleGamma (N : ℕ) (f : ℝ → ℂ) : ℂ :=
  mangoldtMellin N f 0 + mangoldtMellin N f 1 +
    (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ,
      mangoldtMellin N f (1/2 + Complex.I * r) * (EF.gammaBracket r : ℂ)

/-- The formula for the sharply truncated weighted sum, with absolute
convergence over all nontrivial zeta zeros for each fixed test. -/
theorem mangoldt_finite_sum_explicit (N : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    Summable (fun ρ => ‖mangoldtZeroTerm N f ρ‖) ∧
    (∑ n ∈ Finset.Ioc 0 N, ((Λ n / (n : ℝ) : ℝ) : ℂ) * f (Real.log n)) =
      mangoldtPoleGamma N f - ∑' ρ, mangoldtZeroTerm N f ρ := by
  obtain ⟨hs, he⟩ := WeilEF.EF_lit_zetaZeroConfig _ (mangoldtWeilTest_contDiff N hf)
    (mangoldtWeilTest_compact N f)
  simp only [paperFT_mangoldtWeilTest_gammaOf] at hs he
  refine ⟨summable_norm_iff.mpr hs, ?_⟩
  have h₀ : (1/2 : ℂ) + Complex.I * (Complex.I/2) = 0 := by
    rw [← mul_div_assoc, Complex.I_mul_I]
    ring
  have h₁ : (1/2 : ℂ) + Complex.I * (-Complex.I/2) = 1 := by
    rw [← mul_div_assoc, mul_neg, Complex.I_mul_I]
    ring
  rw [EF.literatureRHS, mangoldtWeilTest_prime_sum] at he
  simp only [paperFT_mangoldtWeilTest, h₀, h₁] at he
  unfold mangoldtPoleGamma mangoldtZeroTerm
  rw [he]
  ring

/-- Fourier multiplier with precisely the normalization of the prime probe. -/
def primeProbeMultiplier (T u v : ℝ) : ℂ :=
  (((Real.log T)⁻¹ : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I * ((v / Real.log T : ℝ) : ℂ))

theorem primeProbeMultiplier_contDiff (T u : ℝ) : ContDiff ℝ 2 (primeProbeMultiplier T u) := by
  have hc : ContDiff ℝ 2 (fun v : ℝ => ((v / Real.log T : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff : ContDiff ℝ 2 Complex.ofRealCLM).comp
      (show ContDiff ℝ 2 (fun v : ℝ => v / Real.log T) by fun_prop)
  exact contDiff_const.mul (contDiff_const.mul hc).cexp

/-- The actual-zero amplitude for the sharp finite probe. -/
def explicitZeroProbe (T u : ℝ) : ℂ :=
  mangoldtPoleGamma ⌊T⌋₊ (primeProbeMultiplier T u) -
    ∑' ρ, mangoldtZeroTerm ⌊T⌋₊ (primeProbeMultiplier T u) ρ

theorem primeProbe_zeroTerm_abs_summable (T u : ℝ) :
    Summable (fun ρ => ‖mangoldtZeroTerm ⌊T⌋₊ (primeProbeMultiplier T u) ρ‖) :=
  (mangoldt_finite_sum_explicit ⌊T⌋₊ (primeProbeMultiplier_contDiff T u)).1

theorem primeFourierProbe_eq_explicitZeroProbe (T u : ℝ) :
    primeFourierProbe T u = explicitZeroProbe T u := by
  rw [explicitZeroProbe, ← (mangoldt_finite_sum_explicit ⌊T⌋₊
    (primeProbeMultiplier_contDiff T u)).2, primeFourierProbe]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [primeProbeMultiplier, div_eq_mul_inv, Complex.ofReal_mul, mul_assoc]

theorem primeProbeEnergy_eq_actual_zero_integral (T q : ℝ) :
    primeProbeEnergy T q = ∫ u in (0 : ℝ)..q, ‖explicitZeroProbe T u‖ ^ 2 := by
  simp only [primeProbeEnergy, primeFourierProbe_eq_explicitZeroProbe]

end RiemannResearch.Analysis.MontgomeryPrimeTrace
