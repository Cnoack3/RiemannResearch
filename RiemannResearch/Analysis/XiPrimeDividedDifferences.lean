/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.XiResolventDividedDifferences
import RiemannResearch.Analysis.RealXiPrimeCountBudget

/-!
# Actual zero sums from divided differences of real xi readings

The nodes are xᵢ = qᵢ² and the readings are (ξ′/ξ)(1/2+qᵢ)/qᵢ.
Every order gives an absolutely summable real product over the full
nontrivial zero multiset with analytic multiplicity. If adjoining one
real line violates a proposed upper ratio, an actual zero has ordinate
strictly below the proposed height in absolute value.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.XiPrimeDividedDifferences

open Zeta23 Zeta23.XiPrime ActualZeroOrdinate ActualZeroHorizontalEnergy
open InterlacedXiKernels RealXiPrimeCountBudget

/-- Full analytic multiplicity of a real product contribution. -/
def zeroProductWeight (q : ℕ → ℝ) (n : ℕ) (ρ : ActualZero) : ℝ :=
  (zeroMult (ρ : ℂ) : ℝ) *
    (resolventProduct q n ((ρ : ℂ).re - 1 / 2) (ρ : ℂ).im).re

private theorem strip_displacement (ρ : ActualZero) : |(ρ : ℂ).re - 1 / 2| < 1 / 2 :=
  abs_lt.mpr ⟨by linarith [ρ.property.2.1], by linarith [ρ.property.2.2]⟩

private theorem single_re (q d γ : ℝ) :
    (((q : ℂ) ^ 2 - spectralPoint d γ)⁻¹).re =
      ShiftedXiKernel.kernel q (d ^ 2) (γ ^ 2) := by
  let w : ℂ := (q : ℂ) ^ 2 - spectralPoint d γ
  have hr : w.re = γ ^ 2 + q ^ 2 - d ^ 2 := by
    dsimp [w]
    rw [← Complex.ofReal_pow, Complex.ofReal_re, spectralPoint_re]
    ring
  have hi : w.im = -(2 * d * γ) := by
    dsimp [w]
    rw [← Complex.ofReal_pow, Complex.ofReal_im, spectralPoint_im, zero_sub]
  change (w⁻¹).re = _
  rw [Complex.inv_re, Complex.normSq_apply, hr, hi, ShiftedXiKernel.kernel]
  rw [show (γ ^ 2 + q ^ 2 - d ^ 2) * (γ ^ 2 + q ^ 2 - d ^ 2) +
      (-(2 * d * γ)) * (-(2 * d * γ)) =
      (γ ^ 2 + q ^ 2 - d ^ 2) ^ 2 + 4 * γ ^ 2 * d ^ 2 by ring]
  <;> simp only [div_eq_mul_inv]

/-- The single-resolvent series equals the normalized real xi reading. -/
theorem actual_reading_hasSum {q : ℝ} (hq : 1 / 2 ≤ q) :
    HasSum (fun ρ : ActualZero => (zeroMult (ρ : ℂ) : ℝ) *
      (((q : ℂ) ^ 2 - spectralPoint ((ρ : ℂ).re - 1 / 2) (ρ : ℂ).im)⁻¹).re)
      (xiReading q) := by
  simp_rw [single_re]
  change HasSum (weightedKernel q) (xiReading q)
  simpa only [weightedKernel_tsum hq, xiReading] using (weightedKernel_summable hq).hasSum

/-- A signed divided difference of order n is exactly a convergent product
sum over all nontrivial zeros, with their true analytic multiplicities. -/
theorem actual_dividedDifference_hasSum {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1)) :
    HasSum (zeroProductWeight q (n + 1))
      (dividedDifference n q (fun i => xiReading (q i))) := by
  apply dividedDifference_hasSum (fun ρ : ActualZero => (zeroMult (ρ : ℂ) : ℝ))
    (fun ρ => (ρ : ℂ).re - 1 / 2) (fun ρ => (ρ : ℂ).im) strip_displacement n hq
  exact fun i hi => actual_reading_hasSum (hq.1 i hi)

/-- Every pointwise term in a separated real-line reading is nonnegative. -/
theorem zeroProductWeight_nonneg {q : ℕ → ℝ} {n : ℕ} (hq : Separated q n)
    (ρ : ActualZero) : 0 ≤ zeroProductWeight q n ρ := by
  apply mul_nonneg (Nat.cast_nonneg _)
  have hd := strip_displacement ρ
  have hD := denominator_pos hq (d := |(ρ : ℂ).re - 1 / 2|) (by simpa only [abs_abs] using hd) (ρ : ℂ).im
  exact (div_nonneg zero_le_one hD.le).trans (product_sector hq hd (ρ : ℂ).im).1

/-- The actual product series is absolutely summable at every order. -/
theorem actual_product_abs_summable {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1)) :
    Summable (fun ρ => |zeroProductWeight q (n + 1) ρ|) :=
  (actual_dividedDifference_hasSum hq).summable.congr fun ρ =>
    (abs_of_nonneg (zeroProductWeight_nonneg hq ρ)).symm

/-- All signed divided differences on a separated grid are nonnegative. -/
theorem actual_dividedDifference_nonneg {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1)) :
    0 ≤ dividedDifference n q (fun i => xiReading (q i)) := by
  rw [← (actual_dividedDifference_hasSum hq).tsum_eq]
  exact tsum_nonneg (zeroProductWeight_nonneg hq)

/-- A strict reverse inequality in two consecutive divided differences
certifies an actual zero with absolute ordinate less than T. -/
theorem exists_zero_below_of_moment_ratio {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 2))
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 < C)
    (hbound : C ≤ (q (n + 1)) ^ 2 + T ^ 2 - 1 / 4)
    (hgap : dividedDifference n q (fun i => xiReading (q i)) <
      C * dividedDifference (n + 1) q (fun i => xiReading (q i))) :
    ∃ ρ : ActualZero, |(ρ : ℂ).im| < T := by
  by_contra! h
  have hl := actual_dividedDifference_hasSum (hq.of_le (Nat.le_succ (n + 1)))
  have hr := actual_dividedDifference_hasSum hq
  have hs := hl.sub (hr.mul_left C)
  have hv (ρ : ActualZero) : 0 ≤ zeroProductWeight q (n + 1) ρ -
      C * zeroProductWeight q (n + 2) ρ := by
    let d := (ρ : ℂ).re - 1 / 2
    let γ := (ρ : ℂ).im
    let m : ℝ := zeroMult (ρ : ℂ)
    have hd : |d| < 1 / 2 := strip_displacement ρ
    have hg : T ^ 2 ≤ γ ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hT (h ρ) 2
    have hdl := abs_lt.mp hd
    have hsmall : d ^ 2 < 1 / 4 := by
      nlinarith only [mul_pos (show 0 < 1 / 2 - d by linarith)
        (show 0 < 1 / 2 + d by linarith)]
    have hp := product_mass_residual_nonneg hq hd γ hC (by linarith only [hbound, hg, hsmall])
    have hm := mul_nonneg (show 0 ≤ m from Nat.cast_nonneg _) hp
    change 0 ≤ m * (resolventProduct q (n + 1) d γ).re -
      C * (m * (resolventProduct q (n + 2) d γ).re)
    linarith only [hm]
  have hres : 0 ≤ dividedDifference n q (fun i => xiReading (q i)) -
      C * dividedDifference (n + 1) q (fun i => xiReading (q i)) := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg hv
  linarith only [hgap, hres]

/--
info: 'RiemannResearch.Analysis.XiPrimeDividedDifferences.actual_dividedDifference_hasSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms actual_dividedDifference_hasSum

/--
info: 'RiemannResearch.Analysis.XiPrimeDividedDifferences.exists_zero_below_of_moment_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_zero_below_of_moment_ratio

end RiemannResearch.Analysis.XiPrimeDividedDifferences
