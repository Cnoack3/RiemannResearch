/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergInversion
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergMellin
import RiemannResearch.Analysis.QuadraticSelbergSeries
import RiemannResearch.Analysis.QuadraticSelbergMain
import RiemannResearch.Analysis.QuadraticSelbergDecay
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

/-!
# The localized arithmetic sum as an actual Mellin integral

The contour is the line of absolute convergence. No shift or asymptotic
estimate is used here.
-/

noncomputable section
open MeasureTheory
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

theorem rightLine_eq (t : ℝ) :
    dyadicMellin (rightLine t) = dyadicWeight (rightLine t) := by
  have h : (rightLine t).re = 2 := by simp [rightLine]
  have h₀ : rightLine t ≠ 0 := fun he => by simp [he] at h
  have h₁ : rightLine t ≠ 1 := fun he => by simp [he] at h
  rw [dyadicWeight_eq h₀ h₁, dyadicMellin_eq h₀ h₁]

private theorem integral_term {X : ℝ} (hX : 0 < X) (n : ℕ) :
    (∫ t : ℝ, ((lambdaTwo n : ℂ) / (n : ℂ) ^ rightLine t) *
      (Complex.exp (rightLine t * Real.log X) * dyadicWeight (rightLine t))) =
        (2 * Real.pi : ℂ) * ((window X n * lambdaTwo n : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with hn | hn
  · subst n
    simp [lambdaTwo]
  have hpos : (0 : ℝ) < n := by positivity
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have h : Integrable (fun t => dyadicMellin (rightLine t)) := by
    simp_rw [rightLine_eq]
    simpa [rightLine] using vertical_integrable 0
  let x := Real.log (n : ℝ) - Real.log X
  have he : window 1 (Real.exp x) = window X n := by
    unfold x window
    rw [Real.exp_sub, Real.exp_log hpos, Real.exp_log hX]
    rw [div_div_eq_mul_div, div_div_eq_mul_div, one_mul]
    ring_nf
  have hi := invert_window h x
  rw [he] at hi
  have hz : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [Complex.ofReal_log hpos.le, Complex.ofReal_natCast]
  have hi' := congrArg (fun y : ℂ => (lambdaTwo n : ℂ) * y) hi
  rw [← integral_const_mul] at hi'
  refine Eq.trans ?_ (hi'.trans ?_)
  · apply integral_congr_ae
    filter_upwards [] with t
    rw [Complex.cpow_def_of_ne_zero hn', hz, rightLine_eq, div_eq_mul_inv,
      ← Complex.exp_neg]
    dsimp only [x]
    rw [Complex.ofReal_neg, Complex.ofReal_sub, mul_neg, mul_sub, neg_sub,
      Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    rw [mul_comm (Real.log (n : ℝ) : ℂ)]
    ring
  · push_cast
    ring

def integrand (Y : ℝ) (s : ℂ) :=
  deriv (deriv riemannZeta) s / riemannZeta s *
    (Complex.exp (s * Y) * dyadicWeight s)

/-- Unconditional Mellin inversion with exact endpoint cutoffs. -/
theorem arithmetic_integral (j : ℕ) :
    let X := (2 : ℝ) ^ j
    (∫ t : ℝ, integrand (Real.log X) (rightLine t)) =
      (2 * Real.pi : ℂ) *
        ↑(∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (j + 1)), window X n * lambdaTwo n) := by
  let X := (2 : ℝ) ^ j
  have hX : 0 < X := by positivity
  have h := (lambdaTwo_vertical_integral (vertical_integrable (Real.log X))).2
  change HasSum (fun n : ℕ => ∫ t : ℝ, ((lambdaTwo n : ℂ) / (n : ℂ) ^ rightLine t) *
    (Complex.exp (rightLine t * Real.log X) * dyadicWeight (rightLine t)))
    (∫ t : ℝ, integrand (Real.log X) (rightLine t)) at h
  simp_rw [integral_term hX] at h
  dsimp only
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply h.unique
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rcases eq_or_ne n 0 with hn₀ | hn₀
  · simp [hn₀, lambdaTwo]
  have hh : 2 ^ (j + 1) < n := lt_of_not_ge fun h =>
    hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn₀, h⟩)
  have hh' : 2 * X < (n : ℝ) := by
    rw [mul_comm]
    unfold X
    rw [← pow_succ]
    exact_mod_cast hh
  have hw : window X n = 0 :=
    max_eq_left (min_le_of_right_le (sub_nonpos.mpr
      ((div_le_iff₀ (show 0 < (n : ℝ) by positivity)).mpr (by linarith))))
  simp [hw]

theorem weight_critical (t : ℝ) :
    dyadicWeight (1 / 2 + t * Complex.I) = (multiplier t : ℂ) := by
  have h₀ : (1 : ℂ) / 2 + t * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have h₁ : (1 : ℂ) / 2 + t * Complex.I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  rw [dyadicWeight_eq h₀ h₁, ← dyadicMellin_eq h₀ h₁, dyadicMellin_critical]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.arithmetic_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arithmetic_integral

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.weight_critical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weight_critical

end RiemannResearch.Analysis.QuadraticSelbergWindow
