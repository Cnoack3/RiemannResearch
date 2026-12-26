/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Dirichlet series for the localized Selberg statistic

This proves the Dirichlet series identity used in the Mellin calculation in
`THEOREM_CATALOG_QUADRATIC_SELBERG_20261226.md`. The coefficients here are
the same ones that enter the finite sum defining the dyadic residual.
-/

noncomputable section
open Filter LSeries ArithmeticFunction
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

private abbrev vm (n : ℕ) : ℂ := vonMangoldt n

private theorem lambdaTwo_coeff :
    (fun n : ℕ => (lambdaTwo n : ℂ)) = logMul vm + convolution vm vm := by
  funext n
  simp only [Pi.add_apply, convolution_def,
    Nat.sum_divisorsAntidiagonal (fun d e => vm d * vm e)]
  simp only [lambdaTwo, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    vm, logMul, Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [mul_comm (vonMangoldt n : ℂ)]

private theorem vm_prod {s : ℂ} (hs : 1 < s.re) :
    -(LSeries vm s * riemannZeta s) = deriv riemannZeta s := by
  have h : LSeries vm s = -deriv riemannZeta s / riemannZeta s :=
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [h, div_mul_cancel₀ _ (riemannZeta_ne_zero_of_one_lt_re hs), neg_neg]

/-- The Dirichlet series of Λ₂ converges absolutely in the half-plane of
real part greater than one. This proof uses no zero-location hypotheses. -/
theorem lambdaTwo_series {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (lambdaTwo n : ℂ)) s
      (deriv (deriv riemannZeta) s / riemannZeta s) := by
  have hconv : abscissaOfAbsConv vm ≤ ((1 : ℝ) : EReal) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      LSeriesSummable_vonMangoldt (s := (y : ℂ)) hy
  have ha : abscissaOfAbsConv vm < s.re :=
    hconv.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  have hv : LSeriesSummable vm s := LSeriesSummable_vonMangoldt hs
  have hp : s ≠ 1 := fun e => (ne_of_gt hs) (by rw [e, Complex.one_re])
  have hne : (fun z => -(LSeries vm z * riemannZeta z)) =ᶠ[𝓝 s] deriv riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact vm_prod hz
  have hd := ((LSeries_hasDerivAt ha).mul
    (differentiableAt_riemannZeta hp).hasDerivAt).neg
  have hdiff : deriv (deriv riemannZeta) s =
      -(-LSeries (logMul vm) s * riemannZeta s + LSeries vm s * deriv riemannZeta s) :=
    hne.deriv_eq.symm.trans hd.deriv
  have hsum := (LSeriesSummable_logMul_of_lt_re ha).LSeriesHasSum.add
    (hv.LSeriesHasSum.convolution hv.LSeriesHasSum)
  rw [lambdaTwo_coeff]
  refine LSeriesHasSum_iff.mpr ⟨hsum.LSeriesSummable, ?_⟩
  rw [hsum.LSeries_eq, hdiff, ← vm_prod hs, eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)]
  ring

/-- The plain series with denominator n^s, including the zero term at n = 0. -/
theorem hasSum_lambdaTwo {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (lambdaTwo n : ℂ) / (n : ℂ) ^ s)
      (deriv (deriv riemannZeta) s / riemannZeta s) := by
  have h := lambdaTwo_series hs
  have h0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have he : (fun n : ℕ => (lambdaTwo n : ℂ) / (n : ℂ) ^ s) =
      term (fun n => (lambdaTwo n : ℂ)) s := by
    funext n
    rw [term_of_ne_zero' h0]
  rw [he]
  exact h

/-- A single majorant suffices for the full vertical line, including n = 0. -/
theorem lambdaTwo_vertical_norm {s : ℂ} (hs : s.re = 2) (n : ℕ) :
    ‖(lambdaTwo n : ℂ) / (n : ℂ) ^ s‖ = ‖lambdaTwo n‖ / (n : ℝ) ^ 2 := by
  rw [norm_div, Complex.norm_real,
    Complex.norm_natCast_cpow_of_re_ne_zero n (by rw [hs]; norm_num), hs, Real.rpow_two]

theorem lambdaTwo_majorant :
    Summable (fun n : ℕ => ‖lambdaTwo n‖ / (n : ℝ) ^ 2) := by
  have h := (hasSum_lambdaTwo (s := 2) (by norm_num)).summable.norm
  simpa only [lambdaTwo_vertical_norm (s := 2) (by norm_num)] using h

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.hasSum_lambdaTwo' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasSum_lambdaTwo

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.lambdaTwo_majorant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lambdaTwo_majorant

open MeasureTheory

/-- The line integral of ζ″/ζ against an arbitrary integrable kernel is
integrable, and can be evaluated by integrating the Dirichlet series termwise. -/
theorem lambdaTwo_vertical_integral {K : ℝ → ℂ} (hK : Integrable K) :
    Integrable (fun t : ℝ =>
      (deriv (deriv riemannZeta) (2 + (t : ℂ) * Complex.I) /
        riemannZeta (2 + (t : ℂ) * Complex.I)) * K t) ∧
    HasSum (fun n : ℕ => ∫ t : ℝ,
      ((lambdaTwo n : ℂ) / (n : ℂ) ^ (2 + (t : ℂ) * Complex.I)) * K t)
      (∫ t : ℝ, (deriv (deriv riemannZeta) (2 + (t : ℂ) * Complex.I) /
        riemannZeta (2 + (t : ℂ) * Complex.I)) * K t) := by
  let z (t : ℝ) := 2 + (t : ℂ) * Complex.I
  let b (n : ℕ) := ‖lambdaTwo n‖ / (n : ℝ) ^ 2
  let F (n : ℕ) (t : ℝ) := ((lambdaTwo n : ℂ) / (n : ℂ) ^ z t) * K t
  let G (t : ℝ) := (deriv (deriv riemannZeta) (z t) / riemannZeta (z t)) * K t
  have hz (t : ℝ) : (z t).re = 2 := by simp [z]
  have hc : Continuous z := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hp : Continuous (fun t : ℝ => (n : ℂ) ^ z t) := by
      apply hc.const_cpow
      exact Or.inr fun t h => by simpa [h] using hz t
    exact (measurable_const.div hp.measurable).aestronglyMeasurable.mul hK.aestronglyMeasurable
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = b n * ‖K t‖ := by
    dsimp only [F, b]
    rw [norm_mul, lambdaTwo_vertical_norm (hz t)]
  have hsum (t : ℝ) : HasSum (fun n => F n t) (G t) :=
    (hasSum_lambdaTwo (s := z t) (by rw [hz]; norm_num)).mul_right (K t)
  have hib : Integrable (fun t => ∑' n, b n * ‖K t‖) := by
    have hb (t : ℝ) : (∑' n, b n * ‖K t‖) = (∑' n, b n) * ‖K t‖ :=
      (lambdaTwo_majorant.hasSum.mul_right ‖K t‖).tsum_eq
    simp_rw [hb]
    exact hK.norm.const_mul _
  constructor
  · have hg : AEStronglyMeasurable G volume := by
      exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℕ))
        (f := fun s t => ∑ n ∈ s, F n t)
        (fun s => s.aestronglyMeasurable_fun_sum fun n _ => hm n)
        (Eventually.of_forall hsum)
    refine hib.mono' hg (Eventually.of_forall fun t => ?_)
    change ‖G t‖ ≤ ∑' n, b n * ‖K t‖
    rw [← (hsum t).tsum_eq]
    simpa only [hnorm] using norm_tsum_le_tsum_norm (hsum t).summable.norm
  · exact hasSum_integral_of_dominated_convergence (F := F) (f := G)
      (fun n t => b n * ‖K t‖) hm
      (fun n => Eventually.of_forall fun t => (hnorm n t).le)
      (Eventually.of_forall fun t => lambdaTwo_majorant.mul_right ‖K t‖)
      hib (Eventually.of_forall hsum)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.lambdaTwo_vertical_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lambdaTwo_vertical_integral

end RiemannResearch.Analysis.QuadraticSelbergWindow
