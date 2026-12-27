/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergMass
import RiemannResearch.Analysis.QuadraticSelbergTwo
import RiemannResearch.Analysis.QuadraticSelbergLowFrequency
import RiemannResearch.Analysis.QuadraticSelbergFixedPrime
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.QuadraticSelbergParseval
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Uniform small-prime range and the size of the prime-two limit

Bounding each alias by one gives a quadratic upper bound for the
energy. The total charge estimate also places the limiting amplitudes
in the first positive sine lobe for every integer from 2 through 535.
A one-sided condition at any one such logarithm is sufficient. Its
vanishing remains a separate arithmetic question.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

theorem coefficient_le_charge (φ : ℝ) : coefficient φ ≤ totalCharge := by
  refine (alias_inner_summable charge angle summable_charge φ).tsum_le_tsum
    (fun ρ => ?_) summable_charge
  exact mul_le_of_le_one_right (charge_nonneg _) (alias_le_one _ _)

theorem energy_le_charge_sq : energy ≤ totalCharge ^ 2 := by
  have h := (square_mass_summable charge angle summable_charge).tsum_le_tsum
    (fun ρ => mul_le_mul_of_nonneg_left (coefficient_le_charge (angle ρ)) (charge_nonneg ρ))
    (summable_charge.mul_right totalCharge)
  rw [tsum_mul_right] at h
  rw [pow_two]
  exact h

theorem two_le_charge_sq (rh : RiemannHypothesis) {r : ℝ}
    (ht : Tendsto (sineResponse residual 2) atTop (𝓝 r)) :
    r ≤ Real.log 2 * totalCharge ^ 2 :=
  (two_response_bounds rh ht).2.trans
    (mul_le_mul_of_nonneg_left energy_le_charge_sq (Real.log_pos (by norm_num)).le)

theorem two_lt_quarter_log (rh : RiemannHypothesis) {r : ℝ}
    (ht : Tendsto (sineResponse residual 2) atTop (𝓝 r)) :
    r < Real.log 2 / 4 := by
  have hq : totalCharge ^ 2 < 1 / 4 := by
    nlinarith only [totalCharge_nonneg, totalCharge_lt_half rh]
  rw [div_eq_mul_one_div]
  exact (two_le_charge_sq rh ht).trans_lt
    (mul_lt_mul_of_pos_left hq (Real.log_pos (by norm_num)))

private theorem small_integer_log {p : ℕ} (hp : 1 < p) (hu : p ≤ 535) :
    Real.log (p : ℝ) < 2 * Real.pi := by
  have h₁ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have h₂ : (p : ℝ) ≤ 2 ^ 9 * (10223 / 10000 : ℝ) ^ 2 :=
    (show (p : ℝ) ≤ 535 by exact_mod_cast hu).trans (by norm_num)
  have h := Real.log_le_log h₁ h₂
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10223 / 10000)
  linarith only [h, hl, Real.log_two_lt_d9, Real.pi_gt_d4]

/-- An individual test at any prime in this range suffices. In fact
primality plays no role after the numerical phase bound. -/
theorem small_prime_iff_localized (rh : RiemannHypothesis) {p : ℕ}
    (hp : 1 < p) (hu : p ≤ 535) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ M : ℕ in atTop, sineResponse residual p M ≤ ε) ↔
      DilationCap residual 0 := by
  apply log_iff_localized rh hp
  have hpos := Real.log_pos (by exact_mod_cast hp : (1 : ℝ) < p)
  refine (mul_lt_mul_of_pos_left (totalCharge_lt_half rh) hpos).trans ?_
  linarith only [small_integer_log hp hu]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.coefficient_le_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficient_le_charge

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.energy_le_charge_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_le_charge_sq

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_le_charge_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_le_charge_sq

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_lt_quarter_log' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_lt_quarter_log

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.small_prime_iff_localized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_prime_iff_localized

end RiemannResearch.Analysis.QuadraticSelbergWindow
