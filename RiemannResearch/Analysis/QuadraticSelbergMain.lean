/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergPoles
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The exact main term for the dyadic second von Mangoldt window

The product of divided differences extends the Mellin weight through both
removable points. Its derivative at one determines the centering constant
in THEOREM_CATALOG_QUADRATIC_SELBERG_20261226.md.
-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.QuadraticSelbergWindow

local notation "ℓ" => (Real.log 2 : ℂ)

/-- Entire extension of (2^s − 1)/s. -/
def dyadicFactor : ℂ → ℂ := dslope (fun z : ℂ => Complex.exp (z * ℓ)) 0

/-- Mellin weight W(s−1/2) in the unshifted Dirichlet variable s. -/
def dyadicWeight (s : ℂ) : ℂ := dyadicFactor s * dyadicFactor (1 - s)

private theorem exp_mul_deriv (s y : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (z * y)) (Complex.exp (s * y) * y) s := by
  simpa only [Function.comp_def, id_eq, one_mul] using
    (Complex.hasDerivAt_exp (s * y)).comp s ((hasDerivAt_id s).mul_const y)

private theorem exp_log_two : Complex.exp ℓ = 2 := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem dyadicFactor_analytic (s : ℂ) : AnalyticAt ℂ dyadicFactor s := by
  have hd : Differentiable ℂ (fun z : ℂ => Complex.exp (z * ℓ)) :=
    fun z => (exp_mul_deriv z ℓ).differentiableAt
  exact ((Complex.differentiableOn_dslope (by simp : Set.univ ∈ 𝓝 (0 : ℂ))).mpr
    hd.differentiableOn).analyticOnNhd isOpen_univ s (Set.mem_univ s)

private theorem dyadicWeight_hasDeriv (s : ℂ) :
    HasDerivAt dyadicWeight (deriv dyadicFactor s * dyadicFactor (1 - s) +
      dyadicFactor s * (deriv dyadicFactor (1 - s) * (0 - 1))) s :=
  (dyadicFactor_analytic s).differentiableAt.hasDerivAt.mul
    ((dyadicFactor_analytic (1 - s)).differentiableAt.hasDerivAt.comp s
      ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)))

theorem dyadicWeight_analytic (s : ℂ) : AnalyticAt ℂ dyadicWeight s :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Eventually.of_forall fun z => (dyadicWeight_hasDeriv z).differentiableAt)

theorem dyadicFactor_mul (s : ℂ) :
    s * dyadicFactor s = Complex.exp (s * ℓ) - 1 := by
  simpa only [sub_zero, smul_eq_mul, dyadicFactor, zero_mul, Complex.exp_zero] using
    sub_smul_dslope (fun z : ℂ => Complex.exp (z * ℓ)) 0 s

theorem dyadicWeight_eq {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    dyadicWeight s = (3 - Complex.exp (s * Real.log 2) -
      Complex.exp ((1 - s) * Real.log 2)) / (s * (1 - s)) := by
  have h : Complex.exp (s * ℓ) * Complex.exp ((1 - s) * ℓ) = 2 := by
    rw [← Complex.exp_add, show s * ℓ + (1 - s) * ℓ = ℓ by ring, exp_log_two]
  rw [eq_div_iff (mul_ne_zero h₀ (sub_ne_zero.mpr h₁.symm))]
  calc
    _ = s * dyadicFactor s * ((1 - s) * dyadicFactor (1 - s)) := by
      unfold dyadicWeight
      ring
    _ = _ := by
      rw [dyadicFactor_mul, dyadicFactor_mul, sub_mul, mul_sub, h]
      ring

private theorem dyadicFactor_relation (s : ℂ) :
    dyadicFactor s + s * deriv dyadicFactor s = Complex.exp (s * ℓ) * ℓ := by
  have hd : HasDerivAt (fun z => z * dyadicFactor z)
      (dyadicFactor s + s * deriv dyadicFactor s) s := by
    have h := (hasDerivAt_id s).mul (dyadicFactor_analytic s).differentiableAt.hasDerivAt
    simp only [id_eq, one_mul] at h
    exact h
  rw [show (fun z => z * dyadicFactor z) = (fun z => Complex.exp (z * ℓ) - 1) from
    funext dyadicFactor_mul] at hd
  exact hd.unique ((exp_mul_deriv s ℓ).sub_const 1)

private theorem dyadicFactor_one : dyadicFactor 1 = 1 := by
  have h := dyadicFactor_mul 1
  rw [one_mul, one_mul, exp_log_two] at h
  exact h.trans (by norm_num)

private theorem dyadicFactor_zero : dyadicFactor 0 = ℓ := by
  simpa only [zero_mul, add_zero, Complex.exp_zero, one_mul] using dyadicFactor_relation 0

private theorem dyadicFactor_deriv_one : deriv dyadicFactor 1 = 2 * ℓ - 1 := by
  have h := dyadicFactor_relation 1
  rw [dyadicFactor_one, one_mul, one_mul, exp_log_two] at h
  exact eq_sub_of_add_eq' h

private theorem dyadicFactor_deriv_zero : deriv dyadicFactor 0 = ℓ ^ 2 / 2 := by
  have hd : HasDerivAt (fun z => dyadicFactor z + z * deriv dyadicFactor z)
      (deriv dyadicFactor 0 + deriv dyadicFactor 0) 0 := by
    have ha := dyadicFactor_analytic 0
    have h := ha.differentiableAt.hasDerivAt.add ((hasDerivAt_id (0 : ℂ)).mul
      ha.deriv.differentiableAt.hasDerivAt)
    simp only [id_eq, one_mul, zero_mul, add_zero] at h
    exact h
  rw [show (fun z => dyadicFactor z + z * deriv dyadicFactor z) =
    (fun z => Complex.exp (z * ℓ) * ℓ) from funext dyadicFactor_relation] at hd
  have h := hd.unique ((exp_mul_deriv 0 ℓ).mul_const ℓ)
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simpa only [mul_two, sq, zero_mul, Complex.exp_zero, one_mul] using h

theorem dyadicWeight_one : dyadicWeight 1 = ℓ := by
  rw [dyadicWeight, sub_self, dyadicFactor_one, dyadicFactor_zero, one_mul]

theorem deriv_dyadicWeight_one : deriv dyadicWeight 1 = 3 * ℓ ^ 2 / 2 - ℓ := by
  rw [(dyadicWeight_hasDeriv 1).deriv, sub_self, dyadicFactor_one, dyadicFactor_zero,
    dyadicFactor_deriv_one, dyadicFactor_deriv_zero]
  ring

/-- Exact principal part of the full Mellin integrand for X = exp Y. -/
theorem dyadic_weighted_principal (Y : ℝ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 1 ∧
      ∀ᶠ s in 𝓝[≠] (1 : ℂ), deriv (deriv riemannZeta) s / riemannZeta s *
        (Complex.exp (s * Y) * dyadicWeight s) =
        2 * Complex.exp Y * ℓ / (s - 1) ^ 2 +
          2 * Complex.exp Y * ℓ * ((Y : ℂ) - Real.eulerMascheroniConstant + 3 * ℓ / 2 - 1) /
            (s - 1) + r s := by
  have he : AnalyticAt ℂ (fun z : ℂ => Complex.exp (z * Y)) 1 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall fun z => (exp_mul_deriv z Y).differentiableAt)
  let w (s : ℂ) := Complex.exp (s * Y) * dyadicWeight s
  have hw : AnalyticAt ℂ w 1 := he.mul (dyadicWeight_analytic 1)
  have hval : w 1 = Complex.exp Y * ℓ := by simp only [w, one_mul, dyadicWeight_one]
  have hd : deriv w 1 = Complex.exp Y * Y * ℓ + Complex.exp Y * (3 * ℓ ^ 2 / 2 - ℓ) := by
    have h : HasDerivAt w _ 1 := (exp_mul_deriv 1 Y).mul (dyadicWeight_hasDeriv 1)
    rw [h.deriv, one_mul, dyadicWeight_one, ← (dyadicWeight_hasDeriv 1).deriv,
      deriv_dyadicWeight_one]
  obtain ⟨r, hr, h⟩ := weighted_second_at_one hw
  refine ⟨r, hr, ?_⟩
  filter_upwards [h] with s hs
  change deriv (deriv riemannZeta) s / riemannZeta s * w s = _
  rw [hs, hd, hval]
  ring

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.dyadic_weighted_principal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_weighted_principal

end RiemannResearch.Analysis.QuadraticSelbergWindow
