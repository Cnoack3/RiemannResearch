/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.EffectivePrimeTriple
import RiemannResearch.Analysis.GapBlockEquicontinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Uniform bands of growing three-prime orders

Source: the Compact Orbit growing-order question. The relevant quantity
is the physical frequency (order times prime step). The order envelope
may grow at any rate when the primes are chosen at the indicated scale.
Nonzero frequencies on the unfolded scale require a separate analysis.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate RiemannResearch.NumberTheory.PrimeNumberTheorem

/-- The exact zero mode has two missing boundary starts. -/
theorem markedAdjacentGapMean_zero (T : ℝ) :
    markedAdjacentGapMean T 0 0 0 = (validFraction T 2 : ℂ) := by
  simp [markedAdjacentGapMean, ZeroOrdinate.phase_zero, validFraction]

/-- No speed restriction on either order or on the movement of the primes.
Only the sum of the absolute physical frequencies is tested. -/
theorem growing_orders_limit (p q r : ℝ → Nat.Primes) (k l : ℝ → ℤ)
    (h : Tendsto (fun T : ℝ => (|(k T : ℝ) * logPrimeStep (p T) (q T)| +
      |(l T : ℝ) * logPrimeStep (q T) (r T)|) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T => resonantThreePrimeSample T (p T) (q T) (r T) (k T) (l T))
      atTop (𝓝 1) := by
  have hz : Tendsto (fun T => markedAdjacentGapMean T 0 0 0) atTop (𝓝 1) := by
    simpa only [resonantThreePrimeSample_eq, Int.cast_zero, zero_mul] using
      tendsto_resonantThreePrimeSample_fixed (rankedPrime 0) (rankedPrime 1) (rankedPrime 2) 0 0
  have hc := h.mul ((GapBlockEquicontinuity.coefficient_tendsto_one 0).const_mul (2 * Real.pi))
  rw [zero_mul] at hc
  have he : Tendsto (fun T => resonantThreePrimeSample T (p T) (q T) (r T) (k T) (l T) -
      markedAdjacentGapMean T 0 0 0) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hc
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    have hl := Real.log_pos ht
    rw [resonantThreePrimeSample_eq]
    refine (markedAdjacentGapMean_lipschitz (zero_lt_one.trans ht).le 0 _ _ 0 0).trans ?_
    simp only [sub_zero, GapBlockEquicontinuity.coefficient, Nat.sub_zero]
    exact le_of_eq (by field_simp)
  simpa using he.add hz

/-- A single rank schedule, chosen before k and l, works for *all* orders
in a prescribed growing square. The resulting primes are at most 32 times
the explicit cutoff. -/
theorem arbitrary_order_band (B : ℝ → ℝ) :
    ∃ j : ℝ → ℕ, (∀ T,
      let M := tripleCutoff (max 1 (B T))
      M < nth_prime (j T) ∧ nth_prime (j T + 2) ≤ 32 * M) ∧
    ∀ k l : ℝ → ℤ, (∀ᶠ T in atTop, |(k T : ℝ)| ≤ B T ∧ |(l T : ℝ)| ≤ B T) →
      Tendsto (fun T => resonantThreePrimeSample T (rankedPrime (j T))
        (rankedPrime (j T + 1)) (rankedPrime (j T + 2)) (k T) (l T)) atTop (𝓝 1) := by
  let A := fun T => max 1 (B T)
  let M := fun T => tripleCutoff (A T)
  choose j hj using (fun T => effective_primeTriple (M T) (le_max_left _ _))
  refine ⟨j, fun T => ⟨(hj T).2.2.1, (hj T).2.2.2.1⟩, ?_⟩
  intro k l h
  apply growing_orders_limit
  apply squeeze_zero' _ _ (Real.tendsto_log_atTop.const_div_atTop 2)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
    exact div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.log_pos ht).le
  filter_upwards [eventually_gt_atTop (1 : ℝ), h] with T ht hkl
  have ha : 1 ≤ A T := le_max_left _ _
  have hb : B T ≤ A T := le_max_right _ _
  have hap : 0 < A T := zero_lt_one.trans_le ha
  have hcost : tripleHalfSpan (j T) ≤ 1 / A T :=
    (hj T).2.2.2.2.trans (tripleCutoff_price ha le_rfl)
  have h1 := (le_div_iff₀ hap).mp hcost
  have hs := logPrimeStep_pos (rankedPrime_next (j T)).1
  have hu := logPrimeStep_pos (rankedPrime_next (j T + 1)).1
  apply div_le_div_of_nonneg_right _ (Real.log_pos ht).le
  rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hu]
  unfold tripleHalfSpan at h1
  linarith only [h1, mul_le_mul_of_nonneg_right (hkl.1.trans hb) hs.le,
    mul_le_mul_of_nonneg_right (hkl.2.trans hb) hu.le]

/-- At a positive critical frequency the actual integer order diverges,
uniformly in the choice of moving consecutive primes. -/
theorem critical_order_diverges {ξ : ℝ} (hξ : 0 < ξ) (B : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ p q : Nat.Primes, NextPrime p q →
      B ≤ (roundedOrder (logPrimeStep p q) (ξ * (Real.log T / (2 * Real.pi))) : ℝ) := by
  have hh : Tendsto (fun T => ξ * (Real.log T / (2 * Real.pi))) atTop atTop :=
    (Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)).const_mul_atTop hξ
  filter_upwards [hh.eventually (eventually_ge_atTop ((max B 0 + 1 / 2) * Real.log 2))]
    with T ht p q hp
  have hs := logPrimeStep_pos hp.1
  have hr := (abs_le.mp (roundedOrder_error hs (ξ * (Real.log T / (2 * Real.pi))))).1
  have h := (mul_le_mul_of_nonneg_left hp.logPrimeStep_le
    (show 0 ≤ max B 0 + 1/2 by positivity)).trans ht
  apply le_of_mul_le_mul_right _ hs
  linarith only [hr, h, mul_le_mul_of_nonneg_right (le_max_left B 0) hs.le]

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.critical_order_diverges'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms critical_order_diverges

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.growing_orders_limit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms growing_orders_limit

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.arbitrary_order_band'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms arbitrary_order_band

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
