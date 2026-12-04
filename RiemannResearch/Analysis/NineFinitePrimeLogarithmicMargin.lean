/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.NineFactorialPrimeCutoff
import RiemannResearch.Analysis.FinitePrimeMomentCriterion
import RiemannResearch.Analysis.PrimeMomentLogarithmicMargin

/-!
# Literal ordinary-prime moments at every integer center s≥2

Taking only ordinary primes p≤9^k at order k retains the full critical-line
tangent threshold at every integer real center s≥2. The unconditional
logarithmic bound and the cofinal arithmetic RH equivalence use this same
cutoff independent of the center.
-/

noncomputable section
open scoped ArithmeticFunction BigOperators NNReal ENNReal
namespace RiemannResearch.Analysis.NineFinitePrimeLogarithmicMargin

open FactorialPrimeMomentTail FactorialPrimeMoments FiniteFactorialGrowth PurePrimeFactorialHeads
open IntegerPrimeDisks IntegerPrimeMomentCriterion FinitePrimeMomentCriterion NineFactorialPrimeCutoff
open PrimeMomentLogarithmicMargin

def primeGrowth (s : ℕ) : ℝ≥0∞ := growth (fun k => pureCoefficient s k (9^k))

theorem prime_growth_iff_actual (n : ℕ) (r : ℝ≥0) (hr : (r:ℝ) ≤ radius n) :
    primeGrowth (n+2) ≤ (r:ℝ≥0∞)⁻¹ ↔ rootGrowth (center n:ℂ) ≤ (r:ℝ≥0∞)⁻¹ := by
  have hc : (center n:ℂ) = ((n+2:ℕ):ℂ) := by unfold center;push_cast <;> rfl
  have hs : (r:ℝ) ≤ ((n+2:ℕ):ℝ)-1/2 := by
    simpa only [radius,center,Nat.cast_add,Nat.cast_ofNat] using hr
  rw [hc,←growth_full_eq_actual (n+2)]
  unfold primeGrowth
  exact (pure_growth_iff (n+2) nineCutoff r hs).trans (nine_cutoff_growth_iff (by omega) r hs)

theorem prime_log_bounds_iff_actual (n : ℕ) (r : ℝ≥0) (hr : (r:ℝ) ≤ radius n) :
    (∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < (r:ℝ) → ∃ B : ℕ, ∀ k : ℕ,
      |1/(((n+2:ℕ):ℝ)-1)^(k+1) -
        ∑ p ∈ (Finset.range (9^k+1)).filter Nat.Prime,
          (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^(n+2)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      rootGrowth (center n:ℂ) ≤ (r:ℝ≥0∞)⁻¹ := by
  simpa only [pureCoefficient_eq_prime_logs] using
    (growth_iff_rational_bounds (fun k => pureCoefficient (n+2) k (9^k)) r).symm.trans (prime_growth_iff_actual n r hr)

/-- The same finite ordinary-prime cutoff gives the unconditional all-order
logarithmic bound at every integer center, including s=2 and s=3. -/
theorem logarithmic_bound_all_centers (n : ℕ) (q : ℚ) (hq : 0 < (q:ℝ))
    (hr : (q:ℝ) < center n-1+2*ClassicalPrimeDiskMargin.marginConstant/Real.log (center n)) :
    ∃ B : ℕ, ∀ k : ℕ,
      |1/(((n+2:ℕ):ℝ)-1)^(k+1) -
        ∑ p ∈ (Finset.range (9^k+1)).filter Nat.Prime,
          (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^(n+2)| * (q:ℝ)^k ≤ (B:ℝ) :=
  (prime_log_bounds_iff_actual n (logRadius n) (logRadius_le_center_sub_half_all_centers n)).2
    (logarithmic_factorial_prime_growth_all_centers n) q hq hr

/-- The all-center 9^k prime cutoff gives an explicit cofinal RH criterion. -/
theorem cofinal_prime_log_sum_iff_RH :
    (∀ N : ℕ, ∃ n ≥ N, ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < radius n → ∃ B : ℕ, ∀ k : ℕ,
      |1/(((n+2:ℕ):ℝ)-1)^(k+1) -
        ∑ p ∈ (Finset.range (9^k+1)).filter Nat.Prime,
          (Real.log (p:ℝ)^(k+1)/(k.factorial:ℝ))/(p:ℝ)^(n+2)| * (q:ℝ)^k ≤ (B:ℝ)) ↔
      RiemannHypothesis := by
  rw [←cofinal_factorial_prime_growth_iff_RH]
  have h (n : ℕ) := prime_log_bounds_iff_actual n (tangentRadius n) (by rfl)
  constructor
  · intro H N
    obtain ⟨n,hn,hB⟩ := H N
    exact ⟨n,hn,(h n).1 hB⟩
  · intro H N
    obtain ⟨n,hn,hg⟩ := H N
    exact ⟨n,hn,(h n).2 hg⟩

/--
info: 'RiemannResearch.Analysis.NineFinitePrimeLogarithmicMargin.logarithmic_bound_all_centers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logarithmic_bound_all_centers

end RiemannResearch.Analysis.NineFinitePrimeLogarithmicMargin
