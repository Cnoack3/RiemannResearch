/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FinitePrimeMomentCriterion
import RiemannResearch.Analysis.PrimeMomentLogarithmicMargin

/-!
# The logarithmic zero-free gain on finite ordinary-prime moments

For every integer center s≥4 the literal finite sums over ordinary primes
attain the unconditional radius s−1+2E/log(s). This applies to all
derivative orders through the corresponding subradius inequalities.
-/

noncomputable section
open scoped NNReal ENNReal BigOperators
namespace RiemannResearch.Analysis.FinitePurePrimeLogarithmicMargin

open IntegerPrimeDisks FactorialPrimeMomentTail FiniteFactorialGrowth FinitePrimeMomentCriterion
open PurePrimeFactorialHeads PrimeMomentLogarithmicMargin

theorem logarithmic_pure_prime_growth {n : ℕ} (hn : 2 ≤ n) :
    pureGrowth (n+2) ≤ (logRadius n:ℝ≥0∞)⁻¹ := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 4 ≤ center n := by unfold center; linarith only [h]
  exact (pure_dyadic_subradius_iff_actual hn (logRadius n) (logRadius_le_center_sub_half n hs)).2
    (logarithmic_factorial_prime_growth n hs)

theorem logarithmic_pure_rational_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < (logRadius n:ℝ) → ∃ B : ℕ, ∀ k : ℕ,
      |pureCoefficient (n+2) k (dyadicCutoff k)| * (q:ℝ)^k ≤ (B:ℝ) :=
  (growth_iff_rational_bounds _ (logRadius n)).1 (logarithmic_pure_prime_growth hn)

/-- The exact finite ordinary-prime sum and the same E from the classical
zero-free region occur together in this all-center inequality. -/
theorem logarithmic_bound_on_prime_sum {n : ℕ} (hn : 2 ≤ n) (q : ℚ)
    (hq : 0 < (q:ℝ))
    (hr : (q:ℝ) < center n-1+2*ClassicalPrimeDiskMargin.marginConstant/Real.log (center n)) :
    ∃ B : ℕ, ∀ k : ℕ,
      |1/(((n+2:ℕ):ℝ)-1)^(k+1) -
        ∑ p ∈ (Finset.range ((k+1)*2^k+1)).filter Nat.Prime,
          (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^(n+2)| * (q:ℝ)^k ≤ (B:ℝ) := by
  obtain ⟨B,hB⟩ := logarithmic_pure_rational_bounds hn q hq hr
  exact ⟨B,fun k => by simpa only [pureCoefficient_eq_prime_logs,dyadicCutoff] using hB k⟩

/--
info: 'RiemannResearch.Analysis.FinitePurePrimeLogarithmicMargin.logarithmic_pure_prime_growth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logarithmic_pure_prime_growth

end RiemannResearch.Analysis.FinitePurePrimeLogarithmicMargin
