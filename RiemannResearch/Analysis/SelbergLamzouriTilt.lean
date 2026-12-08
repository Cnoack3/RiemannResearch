/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SelbergQuarterAnchor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Selberg's tilted zero count with Lamzouri's critical-line proportion

Lamzouri, Theorem 1.1 (https://arxiv.org/abs/2609.02882v2), gives more than
67.25 percent simple critical-line zeros in lower density. We use the weaker
consequence for all critical-line copies as an explicit analytic input.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem lamzouri_coefficient_lt_of_power {b Z : ℝ} (u d : ℕ) (hZ : 0 ≤ Z)
    (he : (7 * b / 8) * (d : ℝ) = (u : ℝ))
    (hnum : (131 / 800 : ℝ) ^ d * ((165893 / 100000) / (131 / 800) : ℝ) ^ u < Z ^ d) :
    selbergPuncturedCoefficient (269 / 400) b < Z := by
  let m := (131 / 800 : ℝ)
  let x := (microscopicEndpointConstant / 2) / m
  have hm : 0 < m := by norm_num [m]
  have hx : 0 ≤ x := by dsimp [x, m, microscopicEndpointConstant]; positivity
  have hA : microscopicEndpointConstant / 2 ≤ (165893 / 100000 : ℝ) := by
    dsimp [microscopicEndpointConstant]
    linarith only [Real.exp_one_lt_d9]
  have hupper : x ≤ (165893 / 100000 : ℝ) / m := div_le_div_of_nonneg_right hA hm.le
  simp only [selbergPuncturedCoefficient,
    show (1 - (269 / 400 : ℝ)) / 2 = 131 / 800 by norm_num]
  change m * x ^ (7 * b / 8) < Z
  by_contra! hbad
  have lower := pow_le_pow_left₀ hZ hbad d
  have hpow : (x ^ (7 * b / 8)) ^ d = x ^ u := by
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hx, he, Real.rpow_natCast]
  rw [mul_pow, hpow] at lower
  have upper := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hupper u) (pow_nonneg hm.le d)
  exact (not_lt_of_ge (lower.trans upper)) hnum

/-- The tilted right-hand count is eventually below 0.271749 of the total,
simultaneously at all positive real-part displacements. -/
theorem eventually_quarter_tilt_lt_lamzouri
    (hF : ConreyStopLossHypothesis) (hline : CriticalLineProportionAtLeast (269 / 400))
    {a : ℝ} (hs : UniformSelbergDensity a) (ha : 1 / 4 < a) :
    ∀ᶠ T : ℝ in atTop, ∀ y : ℝ, 0 < y →
      (rightInclusiveCount T (1 / 2 + y / Real.log T) / (Ncount 0 T : ℝ)) *
        Real.exp ((1 / 4) * y) < 271749 / 1000000 := by
  apply eventually_selbergTilt_le_optimized hF hline hs ha (by norm_num) (by norm_num)
    (by norm_num)
  apply lamzouri_coefficient_lt_of_power 7 32 <;> norm_num

/-- At rational tilt 169/210 the central line is the unique maximizing abscissa
at every sufficiently large height. -/
theorem eventually_lamzouri_anchor_max
    (hF : ConreyStopLossHypothesis) (hline : CriticalLineProportionAtLeast (269 / 400))
    {a : ℝ} (hs : UniformSelbergDensity a) (ha : 169 / 210 < a) :
    ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1 / 2 ≤ σ →
      let V := rightInclusiveCount T σ * Real.exp ((169 / 210) * ((σ - 1 / 2) * Real.log T))
      V ≤ rightInclusiveCount T (1 / 2) ∧ (V = rightInclusiveCount T (1 / 2) ↔ σ = 1 / 2) := by
  apply eventually_subcritical_anchor_max hF hline hs ha (by norm_num) (by norm_num)
    (by norm_num)
  apply lamzouri_coefficient_lt_of_power 169 240 <;> norm_num

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_quarter_tilt_lt_lamzouri' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_quarter_tilt_lt_lamzouri

/-- info: 'RiemannResearch.Analysis.ActualZeroOrdinate.eventually_lamzouri_anchor_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_lamzouri_anchor_max

end RiemannResearch.Analysis.ActualZeroOrdinate
