/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.XiLogDerivativeDisk
import RiemannResearch.RH.ChebyshevMellin
import RiemannResearch.RH.WeilExplicitFormula.XiPrime.Seam
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.RadiusLiminf

/-!
# Regularized factorial moments of the von Mangoldt series

On Re s > 1 the regularized logarithmic derivative is
1/(s−1) − ∑ Λ(n)n^(−s). At a real center σ>1 the scalar Taylor coefficients
are the signed differences between an explicit geometric sequence and actual
factorial prime-power moments. The archimedean term subtracted from ξ′/ξ is
holomorphic on the entire right half-plane, including at s=1.
-/

noncomputable section
open Complex Filter Set Zeta23 Zeta23.XiPrime
open scoped ArithmeticFunction Topology NNReal ENNReal
namespace RiemannResearch.Analysis.FactorialPrimeMoments

open RiemannResearch.RH.RationalZeroFreeDisks

def mangoldt (n : ℕ) : ℂ := (Λ n : ℝ)

def logWeight (k n : ℕ) : ℂ := Complex.log (n:ℂ)^k * mangoldt n

theorem logWeight_eq_zero_of_not_prime_power {n : ℕ} (hn : ¬ IsPrimePow n) (k : ℕ) :
    logWeight k n = 0 := by
  rw [logWeight,mangoldt,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  simp

theorem logWeight_prime_power {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (k : ℕ) :
    logWeight k (p^e) = Complex.log ((p^e:ℕ):ℂ)^k * (Real.log p:ℂ) := by
  rw [logWeight,mangoldt,ArithmeticFunction.vonMangoldt_apply_pow he,
    ArithmeticFunction.vonMangoldt_apply_prime hp]

def primeMoment (s : ℂ) (k : ℕ) : ℂ := LSeries (logWeight k) s / k.factorial

def coefficient (s : ℂ) (k : ℕ) : ℂ := 1/(s-1)^(k+1)-primeMoment s k

/-- Literal real Euler weight, including zero at n=0. -/
def realTerm (σ : ℝ) (k n : ℕ) : ℝ := (Real.log n)^k * Λ n / (n:ℝ)^σ

def realCoefficient (σ : ℝ) (k : ℕ) : ℝ :=
  1/(σ-1)^(k+1) - (∑' n : ℕ, realTerm σ k n)/(k.factorial:ℝ)

theorem realTerm_cast (σ : ℝ) (k n : ℕ) :
    (realTerm σ k n : ℂ) = LSeries.term (logWeight k) (σ:ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero]
    simp [realTerm]
  · rw [LSeries.term_of_ne_zero hn,logWeight,mangoldt]
    simp only [realTerm,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.natCast_log,Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast]

theorem coefficient_ofReal (σ : ℝ) (k : ℕ) :
    coefficient (σ:ℂ) k = (realCoefficient σ k:ℂ) := by
  simp only [coefficient,primeMoment,realCoefficient,LSeries,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_tsum,realTerm_cast]

def arch (s : ℂ) : ℂ := logDeriv Gammaℝ s + 1/s

def regularized (s : ℂ) : ℂ := logDeriv xi s - arch s

def polePart (s : ℂ) : ℂ := 1/(s-1)

theorem arch_analyticAt {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ arch s := by
  have hn : s ≠ 0 := fun h => by simp [h] at hs
  have hΓ := Zeta23.WeilEF.analyticAt_Gammaℝ hs
  exact (hΓ.deriv.div hΓ (Gammaℝ_ne_zero_of_re_pos hs)).add
    (analyticAt_const.div analyticAt_id hn)

theorem regularized_analyticAt_iff {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ regularized s ↔ ¬ IsNontrivialZero s := by
  constructor
  · intro h
    apply (xi_logDerivative_analyticAt_iff s).mp
    have he : (fun w => regularized w + arch w) = logDeriv xi := by
      funext w
      simp [regularized]
    rw [← he]
    exact h.add (arch_analyticAt hs)
  · intro h
    exact ((xi_logDerivative_analyticAt_iff s).mpr h).sub (arch_analyticAt hs)

theorem regularized_eq_euler {s : ℂ} (hs : 1 < s.re) :
    regularized s = polePart s - LSeries mangoldt s := by
  have hs₁ : s ≠ 1 := fun h => by simp [h] at hs
  have hl := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  change LSeries mangoldt s = _ at hl
  rw [regularized,logDeriv_xi_eq (by linarith) hs₁ (riemannZeta_ne_zero_of_one_lt_re hs),hl]
  unfold arch Lfn polePart logDeriv
  simp only [Pi.div_apply]
  ring

/-- The same prime germ is the convergent Mellin integral of the actual
Chebyshev error, with the Euler pole exactly removed. -/
theorem regularized_eq_chebyshev_mellin {s : ℂ} (hs : 1 < s.re) :
    regularized s = -s*RiemannResearch.RH.ChebyshevMellin.errorMellin s - 1 := by
  have hn : s ≠ 0 := fun h => by norm_num [h] at hs
  have h₁ : s ≠ 1 := fun h => by simp [h] at hs
  have hζ := riemannZeta_ne_zero_of_one_lt_re hs
  have hl := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  change LSeries mangoldt s = _ at hl
  rw [regularized_eq_euler hs,hl,RiemannResearch.RH.ChebyshevMellin.error_mellin_identity hs]
  unfold polePart RiemannResearch.RH.ChebyshevMellin.meromorphicError
  field_simp [hn,hζ,sub_ne_zero.mpr h₁]
  <;> ring

theorem logWeight_eq (k : ℕ) : LSeries.logMul^[k] mangoldt = logWeight k := by
  induction k with
  | zero => ext n; simp [logWeight]
  | succ k ih =>
    ext n
    rw [Function.iterate_succ_apply',ih]
    simp only [LSeries.logMul,logWeight,pow_succ]
    ring

theorem abscissa_lt {s : ℂ} (hs : 1 < s.re) : LSeries.abscissaOfAbsConv mangoldt < s.re := by
  have h : LSeries.abscissaOfAbsConv mangoldt ≤ (1:ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)
  exact h.trans_lt (EReal.coe_lt_coe_iff.mpr hs)

theorem primeMoment_summable {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    LSeriesSummable (logWeight k) s := by
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [← logWeight_eq,LSeries.absicssaOfAbsConv_logPowMul]
  exact abscissa_lt hs

theorem realTerm_summable {σ : ℝ} (hσ : 1 < σ) (k : ℕ) : Summable (realTerm σ k) := by
  have hs : Summable (fun n => LSeries.term (logWeight k) (σ:ℂ) n) :=
    primeMoment_summable (by simpa using hσ) k
  have h := (Complex.hasSum_re hs.hasSum).summable
  have he : (fun n => (LSeries.term (logWeight k) (σ:ℂ) n).re) = realTerm σ k := by
    funext n
    rw [← realTerm_cast,Complex.ofReal_re]
  simpa only [he] using h

/-- Repeated differentiation at the simple pole supplies the geometric term. -/
theorem pole_iterated (k : ℕ) {s : ℂ} (hs : s ≠ 1) :
    iteratedDeriv k polePart s = (-1)^k*(k.factorial:ℂ)/(s-1)^(k+1) := by
  induction k generalizing s with
  | zero => simp [polePart]
  | succ k ih =>
    have hg : iteratedDeriv k polePart =ᶠ[𝓝 s]
        fun w => (-1)^k*(k.factorial:ℂ)*((w-1)^(k+1))⁻¹ := by
      filter_upwards [eventually_ne_nhds hs] with w hw
      simpa only [div_eq_mul_inv] using ih hw
    have hx := ((((hasDerivAt_id s).sub_const 1).pow (k+1)).inv
      (pow_ne_zero _ (sub_ne_zero.mpr hs))).const_mul ((-1)^k*(k.factorial:ℂ))
    simp only [Pi.inv_apply,Pi.pow_apply,id_eq] at hx
    rw [iteratedDeriv_succ,hg.deriv_eq,hx.deriv]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    field_simp [sub_ne_zero.mpr hs]
    <;> ring

/-- The real-axis input is a genuine prime-power factorial moment at every order. -/
theorem iterated_regularized {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    iteratedDeriv k regularized s/(k.factorial:ℂ) = (-1)^k*coefficient s k := by
  have hs₁ : s ≠ 1 := fun h => by simp [h] at hs
  have he : regularized =ᶠ[𝓝 s] (polePart - LSeries mangoldt) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
    exact regularized_eq_euler hw
  have hp : AnalyticAt ℂ polePart s :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs₁)
  have hl := LSeries_analyticOnNhd mangoldt s (abscissa_lt hs)
  rw [he.iteratedDeriv_eq k,iteratedDeriv_sub hp.contDiffAt hl.contDiffAt,pole_iterated k hs₁,
    LSeries_iteratedDeriv k (abscissa_lt hs),logWeight_eq]
  unfold coefficient primeMoment
  have hfactorial : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfactorial,sub_ne_zero.mpr hs₁]

def series (s : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun k => (-1)^k * coefficient s k)

theorem regularized_series_at {s : ℂ} (hs : 1 < s.re) :
    HasFPowerSeriesAt regularized (series s) s := by
  have ha := (regularized_analyticAt_iff (by linarith : 0 < s.re)).mpr
    (fun hzero => by linarith [hzero.2.2])
  have h := AnalyticAt.hasFPowerSeriesAt ha
  have he : (fun k => iteratedDeriv k regularized s / (k.factorial:ℂ)) =
      (fun k => (-1)^k * coefficient s k) := funext (iterated_regularized hs)
  simpa only [series,he] using h

def rootGrowth (s : ℂ) : ℝ≥0∞ :=
  limsup (fun k : ℕ => (↑(‖coefficient s k‖₊^(1/(k:ℝ))) : ℝ≥0∞)) atTop

theorem rootGrowth_ofReal (σ : ℝ) :
    rootGrowth (σ:ℂ) =
      limsup (fun k : ℕ => (↑(‖realCoefficient σ k‖₊^(1/(k:ℝ))) : ℝ≥0∞)) atTop := by
  have hn (k : ℕ) : ‖coefficient (σ:ℂ) k‖₊ = ‖realCoefficient σ k‖₊ := by
    apply NNReal.eq
    change ‖coefficient (σ:ℂ) k‖ = ‖realCoefficient σ k‖
    rw [coefficient_ofReal,Complex.norm_real]
  simp only [rootGrowth,hn]

theorem rootGrowth_eq (s : ℂ) : rootGrowth s = (series s).radius⁻¹ := by
  rw [FormalMultilinearSeries.radius_inv_eq_limsup]
  have hn (k : ℕ) : ‖series s k‖₊ = ‖coefficient s k‖₊ := by
    apply NNReal.eq
    calc
      ‖series s k‖ = ‖(-1:ℂ)^k*coefficient s k‖ :=
        FormalMultilinearSeries.ofScalars_norm ℂ (fun j => (-1)^j*coefficient s j) k
      _ = ‖coefficient s k‖ := by simp
  simp only [rootGrowth,hn]

/--
info: 'RiemannResearch.Analysis.FactorialPrimeMoments.iterated_regularized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterated_regularized

end RiemannResearch.Analysis.FactorialPrimeMoments
