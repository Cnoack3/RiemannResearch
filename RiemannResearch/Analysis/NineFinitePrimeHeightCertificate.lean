/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.NineFinitePrimeLogarithmicMargin
import RiemannResearch.Analysis.IntegerPrimeMomentCriterion
import RiemannResearch.Analysis.SplitXiPrimeHeightBudget
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import Mathlib.Tactic.NormNum

/-! # The finite ordinary-prime critical threshold through center 326

The six real prime readings certify a first zero through height 15. This
discharges the count hypothesis of the signed two-window estimate at 451/25.
Since 326 ≤ (451/25)² + 3/4, the tangent-disk estimate covers every integer
center from 2 through 326. The cutoff at derivative order k is 9^k throughout.
-/

noncomputable section

open scoped BigOperators NNReal ENNReal

namespace RiemannResearch.Analysis.NineFinitePrimeHeightCertificate

open IntegerPrimeDisks IntegerPrimeMomentCriterion NineFinitePrimeLogarithmicMargin

private theorem actual_tangent_through_326 (n : ℕ) (hσ : n + 2 ≤ 326) :
    FactorialPrimeMoments.rootGrowth (center n : ℂ) ≤ (tangentRadius n : ℝ≥0∞)⁻¹ := by
  have hfirst : 0 < Zeta23.Ncount 0 15 := by
    norm_num [XiFirstOrdinateCertificate.count_through_fifteen_eq_one]
  apply FiniteHeightPrimeMomentBounds.factorial_growth_of_height_square n
    (H := 451 / 25) (by norm_num)
  · intro z hz hγ
    exact (SplitXiPrimeHeightBudget.simple_on_line_of_abs_im_le_451_div_25
      hfirst ⟨z, hz⟩ hγ).2.le
  · have hn : (n : ℝ) + 2 ≤ 326 := by exact_mod_cast hσ
    exact hn.trans (by norm_num)

/-- The actual finite ordinary-prime coefficients satisfy the critical upper
bound at every certified center σ=n+2, including both 2 and 326. -/
theorem prime_growth_through_326 (n : ℕ) (hσ : n + 2 ≤ 326) :
    primeGrowth (n + 2) ≤ (tangentRadius n : ℝ≥0∞)⁻¹ :=
  (prime_growth_iff_actual n (tangentRadius n) (by rfl)).2
    (actual_tangent_through_326 n hσ)

/-- At each certified center and each strictly interior rational radius, one
constant controls the literal finite prime sum simultaneously at all orders. -/
theorem prime_log_bounds_through_326 (n : ℕ) (hσ : n + 2 ≤ 326)
    (q : ℚ) (hq : 0 < (q : ℝ)) (hr : (q : ℝ) < radius n) :
    ∃ B : ℕ, ∀ k : ℕ,
      |1 / (((n + 2 : ℕ) : ℝ) - 1) ^ (k + 1) -
        ∑ p ∈ (Finset.range (9 ^ k + 1)).filter Nat.Prime,
          (Real.log (p : ℝ) ^ (k + 1) / (k.factorial : ℝ)) / (p : ℝ) ^ (n + 2)| *
          (q : ℝ) ^ k ≤ (B : ℝ) :=
  (prime_log_bounds_iff_actual n (tangentRadius n) (by rfl)).2
    (actual_tangent_through_326 n hσ) q hq hr

/--
info: 'RiemannResearch.Analysis.NineFinitePrimeHeightCertificate.prime_growth_through_326' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_growth_through_326

/--
info: 'RiemannResearch.Analysis.NineFinitePrimeHeightCertificate.prime_log_bounds_through_326' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_log_bounds_through_326

end RiemannResearch.Analysis.NineFinitePrimeHeightCertificate
